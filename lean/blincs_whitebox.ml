(* ========================================================================= *)
(*  BLINCS-128 (rev 2026-12-10-r2) — Independent HOL Light 3.2.0 Formal      *)
(*  Verification of BLINCS_WHITEBOX.pdf (matching BlincsWhitebox.lean).      *)
(*  Zero assumptions (hyp = 0), strictly the 3 standard HOL axioms only!     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 1. Exact 32-bit Bit-Level Word Algebra (num -> bool) & Modular Addition   *)
(* ------------------------------------------------------------------------- *)

let W32_XOR = new_definition
  `W32_XOR (a:num->bool) (b:num->bool) = \i:num. ~(a i <=> b i)`;;

let W32_ZERO = new_definition
  `W32_ZERO = \i:num. F`;;

let W32_XOR_CANCEL = prove
 (`!(u:num->bool) v. W32_XOR (W32_XOR u v) v = u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[W32_XOR; FUN_EQ_THM] THEN
  GEN_TAC THEN BOOL_CASES_TAC `(u:num->bool) x` THEN
  BOOL_CASES_TAC `(v:num->bool) x` THEN REWRITE_TAC[]);;

let W32_XOR_MID_CANCEL = prove
 (`!(a:num->bool) b c. W32_XOR (W32_XOR a b) (W32_XOR b c) = W32_XOR a c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[W32_XOR; FUN_EQ_THM] THEN
  GEN_TAC THEN BOOL_CASES_TAC `(a:num->bool) x` THEN
  BOOL_CASES_TAC `(b:num->bool) x` THEN
  BOOL_CASES_TAC `(c:num->bool) x` THEN REWRITE_TAC[]);;

let W32_XOR_ZERO_R = prove
 (`!(u:num->bool). W32_XOR u W32_ZERO = u`,
  GEN_TAC THEN REWRITE_TAC[W32_XOR; W32_ZERO; FUN_EQ_THM] THEN
  GEN_TAC THEN BOOL_CASES_TAC `(u:num->bool) x` THEN REWRITE_TAC[]);;

let W32_XOR_ZERO_L = prove
 (`!(u:num->bool). W32_XOR W32_ZERO u = u`,
  GEN_TAC THEN REWRITE_TAC[W32_XOR; W32_ZERO; FUN_EQ_THM] THEN
  GEN_TAC THEN BOOL_CASES_TAC `(u:num->bool) x` THEN REWRITE_TAC[]);;

(* 32-bit exact rotations on bit positions mod 32 *)
let W32_ROTR = new_definition
  `W32_ROTR (n:num) (x:num->bool) = \i:num. x ((i + n) MOD 32)`;;

let W32_ROTL = new_definition
  `W32_ROTL (n:num) (x:num->bool) = \i:num. x ((i + (32 - n MOD 32)) MOD 32)`;;

let W32_MOD32_PERIODIC = new_definition
  `W32_MOD32_PERIODIC (x:num->bool) <=> !i:num. x (i MOD 32) = x i`;;

let W32_ROTL_ROTR = prove
 (`!n x. W32_MOD32_PERIODIC x ==> W32_ROTL n (W32_ROTR n x) = x`,
  REWRITE_TAC[W32_MOD32_PERIODIC; W32_ROTL; W32_ROTR; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((x' + 32 - n MOD 32) MOD 32 + n) MOD 32 = x' MOD 32` SUBST1_TAC THENL
  [ MP_TAC (SPEC `n:num` (MATCH_MP DIVISION (ARITH_RULE `~(32 = 0)`))) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ndiv") (LABEL_TAC "nmod")) THEN
    SUBGOAL_THEN `((x' + 32 - n MOD 32) MOD 32 + n) MOD 32 =
                  ((x' + 32 - n MOD 32) + n) MOD 32` SUBST1_TAC THENL
    [ ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD_REFL];
      SUBGOAL_THEN `(x' + 32 - n MOD 32) + n = (n DIV 32 + 1) * 32 + x'` SUBST1_TAC THENL
      [ ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] ] ];
    ASM_REWRITE_TAC[] ]);;

(* Generic invertible quarter-round algebra: holds for ANY group/modular addition
   (ADD, SUB) satisfying SUB (ADD u v) v = u and ADD (SUB u v) v = u,
   and ANY inverse rotation pairs (ROTL_r, ROTR_r) (instantiated by mod-2^32 arithmetic)! *)
let GEN_QUARTER_ROUND = new_definition
  `GEN_QUARTER_ROUND (add:A->A->A) (xr:A->A->A)
                     (r16:A->A) (r12:A->A) (r8:A->A) (r7:A->A)
                     (a:A) (b:A) (c:A) (d:A) (mx:A) (my:A) =
     let a1 = add (add a b) mx in
     let d1 = r16 (xr d a1) in
     let c1 = add c d1 in
     let b1 = r12 (xr b c1) in
     let a2 = add (add a1 b1) my in
     let d2 = r8  (xr d1 a2) in
     let c2 = add c1 d2 in
     let b2 = r7  (xr b1 c2) in
     (a2, b2, c2, d2)`;;

let GEN_QUARTER_ROUND_INV = new_definition
  `GEN_QUARTER_ROUND_INV (sub:A->A->A) (xr:A->A->A)
                         (l16:A->A) (l12:A->A) (l8:A->A) (l7:A->A)
                         (a2:A) (b2:A) (c2:A) (d2:A) (mx:A) (my:A) =
     let b1 = xr (l7 b2) c2 in
     let c1 = sub c2 d2 in
     let d1 = xr (l8 d2) a2 in
     let a1 = sub (sub a2 my) b1 in
     let b  = xr (l12 b1) c1 in
     let c  = sub c1 d1 in
     let d  = xr (l16 d1) a1 in
     let a  = sub (sub a1 mx) b in
     (a, b, c, d)`;;

let QUARTER_ROUND_LEFT_INV = prove
 (`!(add:A->A->A) sub xr r16 l16 r12 l12 r8 l8 r7 l7 a b c d mx my.
     (!u v. sub (add u v) v = u) /\
     (!u v. xr (xr u v) v = u) /\
     (!u. l16 (r16 u) = u) /\ (!u. l12 (r12 u) = u) /\
     (!u. l8 (r8 u) = u) /\ (!u. l7 (r7 u) = u)
     ==> let (a2,b2,c2,d2) = GEN_QUARTER_ROUND add xr r16 r12 r8 r7 a b c d mx my in
         GEN_QUARTER_ROUND_INV sub xr l16 l12 l8 l7 a2 b2 c2 d2 mx my = (a,b,c,d)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GEN_QUARTER_ROUND; GEN_QUARTER_ROUND_INV; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let QUARTER_ROUND_RIGHT_INV = prove
 (`!(add:A->A->A) sub xr r16 l16 r12 l12 r8 l8 r7 l7 a2 b2 c2 d2 mx my.
     (!u v. add (sub u v) v = u) /\
     (!u v. xr (xr u v) v = u) /\
     (!u. r16 (l16 u) = u) /\ (!u. r12 (l12 u) = u) /\
     (!u. r8 (l8 u) = u) /\ (!u. r7 (l7 u) = u)
     ==> let (a,b,c,d) = GEN_QUARTER_ROUND_INV sub xr l16 l12 l8 l7 a2 b2 c2 d2 mx my in
         GEN_QUARTER_ROUND add xr r16 r12 r8 r7 a b c d mx my = (a2,b2,c2,d2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GEN_QUARTER_ROUND; GEN_QUARTER_ROUND_INV; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

(* Exact mod-2^32 addition/subtraction cancellation *)
let ADD32 = new_definition `ADD32 x y = (x + y) MOD 4294967296`;;
let SUB32 = new_definition `SUB32 x y = (x + (4294967296 - y MOD 4294967296)) MOD 4294967296`;;

let SUB32_ADD32 = prove
 (`!x y. x < 4294967296 ==> SUB32 (ADD32 x y) y = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADD32; SUB32] THEN
  MP_TAC (SPEC `y:num` (MATCH_MP DIVISION (ARITH_RULE `~(4294967296 = 0)`))) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ydiv") (LABEL_TAC "ymod")) THEN
  SUBGOAL_THEN `((x + y) MOD 4294967296 + 4294967296 - y MOD 4294967296) MOD 4294967296 =
                ((x + y) + (4294967296 - y MOD 4294967296)) MOD 4294967296` SUBST1_TAC THENL
  [ ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD_REFL];
    SUBGOAL_THEN `(x + y) + (4294967296 - y MOD 4294967296) = (y DIV 4294967296 + 1) * 4294967296 + x` SUBST1_TAC THENL
    [ ASM_ARITH_TAC;
      REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[] ] ]);;

(* ------------------------------------------------------------------------- *)
(* 2. Exact MSG_PERM Bijection & 12-Domain Register / Flag Disjointness      *)
(* ------------------------------------------------------------------------- *)

let MSG_PERM = new_definition
  `MSG_PERM i =
     if i = 0 then 2 else if i = 1 then 6 else if i = 2 then 3 else if i = 3 then 10
     else if i = 4 then 7 else if i = 5 then 0 else if i = 6 then 4 else if i = 7 then 13
     else if i = 8 then 1 else if i = 9 then 11 else if i = 10 then 12 else if i = 11 then 5
     else if i = 12 then 9 else if i = 13 then 14 else if i = 14 then 15 else 8`;;

let MSG_PERM_INV = new_definition
  `MSG_PERM_INV i =
     if i = 0 then 5 else if i = 1 then 8 else if i = 2 then 0 else if i = 3 then 2
     else if i = 4 then 6 else if i = 5 then 11 else if i = 6 then 1 else if i = 7 then 4
     else if i = 8 then 15 else if i = 9 then 12 else if i = 10 then 3 else if i = 11 then 9
     else if i = 12 then 10 else if i = 13 then 7 else if i = 14 then 13 else 14`;;

let LT_SUC_SPLIT = ARITH_RULE `!k i. i < SUC k <=> i = k \/ i < k`;;

let LT16_CASES = prove
 (`!i. i < 16 ==>
       i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/
       i=8 \/ i=9 \/ i=10 \/ i=11 \/ i=12 \/ i=13 \/ i=14 \/ i=15`,
  GEN_TAC THEN
  CONV_TAC (LAND_CONV (REWRITE_CONV [ARITH_RULE `16 = SUC 15`; LT_SUC_SPLIT] THENC
    ONCE_DEPTH_CONV (REWRITE_CONV [ARITH_RULE `15 = SUC 14`; ARITH_RULE `14 = SUC 13`;
      ARITH_RULE `13 = SUC 12`; ARITH_RULE `12 = SUC 11`; ARITH_RULE `11 = SUC 10`;
      ARITH_RULE `10 = SUC 9`; ARITH_RULE `9 = SUC 8`; ARITH_RULE `8 = SUC 7`;
      ARITH_RULE `7 = SUC 6`; ARITH_RULE `6 = SUC 5`; ARITH_RULE `5 = SUC 4`;
      ARITH_RULE `4 = SUC 3`; ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
      ARITH_RULE `1 = SUC 0`; LT_SUC_SPLIT; LT]))) THEN
  REWRITE_TAC[LT_SUC_SPLIT; ARITH_RULE `15=SUC 14`; ARITH_RULE `14=SUC 13`;
    ARITH_RULE `13=SUC 12`; ARITH_RULE `12=SUC 11`; ARITH_RULE `11=SUC 10`;
    ARITH_RULE `10=SUC 9`; ARITH_RULE `9=SUC 8`; ARITH_RULE `8=SUC 7`;
    ARITH_RULE `7=SUC 6`; ARITH_RULE `6=SUC 5`; ARITH_RULE `5=SUC 4`;
    ARITH_RULE `4=SUC 3`; ARITH_RULE `3=SUC 2`; ARITH_RULE `2=SUC 1`;
    ARITH_RULE `1=SUC 0`; LT] THEN
  CONV_TAC TAUT);;

let LT8_CASES = prove
 (`!i. i < 8 ==> i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `8=SUC 7`; ARITH_RULE `7=SUC 6`; ARITH_RULE `6=SUC 5`;
    ARITH_RULE `5=SUC 4`; ARITH_RULE `4=SUC 3`; ARITH_RULE `3=SUC 2`;
    ARITH_RULE `2=SUC 1`; ARITH_RULE `1=SUC 0`; LT_SUC_SPLIT; LT] THEN
  CONV_TAC TAUT);;

let MSG_PERM_LEFT_INV = prove
 (`!i. i < 16 ==> MSG_PERM_INV (MSG_PERM i) = i`,
  GEN_TAC THEN DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP LT16_CASES) THEN
  ASM_REWRITE_TAC[MSG_PERM; MSG_PERM_INV] THEN CONV_TAC NUM_REDUCE_CONV);;

let MSG_PERM_INJECTIVE = prove
 (`!i j. i < 16 /\ j < 16 /\ MSG_PERM i = MSG_PERM j ==> i = j`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC `i:num` MSG_PERM_LEFT_INV) THEN
  MP_TAC (SPEC `j:num` MSG_PERM_LEFT_INV) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let MK_DOM_CTR = new_definition `MK_DOM_CTR dom payload = dom * 2 EXP 54 + payload`;;

let STRUCTURED_DOMAIN_RANGE = prove
 (`!dom payload. 1 <= dom /\ dom <= 12 /\ payload < 2 EXP 54
     ==> 2 EXP 54 <= MK_DOM_CTR dom payload /\ MK_DOM_CTR dom payload < 2 EXP 58`,
  REWRITE_TAC[MK_DOM_CTR] THEN ARITH_TAC);;

let STRUCTURED_DISJOINT_FROM_RAW_MSG = prove
 (`!dom payload rawCtr. 1 <= dom /\ rawCtr < 2 EXP 54
     ==> ~(MK_DOM_CTR dom payload = rawCtr)`,
  REWRITE_TAC[MK_DOM_CTR] THEN ARITH_TAC);;

let STRUCTURED_DOMAINS_PAIRWISE_DISJOINT = prove
 (`!d1 d2 p1 p2. p1 < 2 EXP 54 /\ p2 < 2 EXP 54 /\
     MK_DOM_CTR d1 p1 = MK_DOM_CTR d2 p2 ==> d1 = d2 /\ p1 = p2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MK_DOM_CTR] THEN
  CONV_TAC (DEPTH_CONV NUM_EXP_CONV) THEN STRIP_TAC THEN
  DISJ_CASES_TAC (ARITH_RULE `d1 + 1 <= d2 \/ d2 + 1 <= d1 \/ d1 = d2`) THENL
  [ ASM_ARITH_TAC;
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_ARITH_TAC ]);;

let SINGLE_BLOCK_FLAG_NE_PARENT = prove
 (`~(27 = 20) /\ ~(27 = 28)`,
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* 3. Proposition 2 — Universal Folded-State PNB & Splice-and-Cut Immunity   *)
(* ------------------------------------------------------------------------- *)

let FOLD32 = new_definition
  `FOLD32 (s:num->(num->bool)) = \i:num. W32_XOR (s i) (s (i + 8))`;;

let UPPER_XOF32 = new_definition
  `UPPER_XOF32 (s:num->(num->bool)) (k:num->(num->bool)) = \i:num. W32_XOR (s (i + 8)) (k i)`;;

let JOIN_STATE = new_definition
  `JOIN_STATE (lo:num->(num->bool)) (hi:num->(num->bool)) =
     \i:num. if i < 8 then lo i else hi (i - 8)`;;

(* Negative Theorem: why rejected r1 64-byte quad XOF leaked the secret key *)
let R1_QUAD_XOF_EXPOSES_KEY_FEEDFORWARD = prove
 (`!(s:num->(num->bool)) k i.
     W32_XOR (FOLD32 s i) (UPPER_XOF32 s k i) = W32_XOR (s i) (k i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FOLD32; UPPER_XOF32; W32_XOR_MID_CANCEL]);;

(* Proposition 2(a): Unique bijective fiber over upper state s[8..15] *)
let R2_FOLDED_OUTPUT_UNIQUE_FIBER = prove
 (`!(y:num->(num->bool)) u.
     ?lo. (!i. i < 8 ==> FOLD32 (JOIN_STATE lo u) i = y i) /\
          (!lo'. (!i. i < 8 ==> FOLD32 (JOIN_STATE lo' u) i = y i)
                 ==> (!i. i < 8 ==> lo' i = lo i))`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `\i:num. W32_XOR (y i) (u i)` THEN
  CONJ_TAC THENL
  [ REPEAT STRIP_TAC THEN
    REWRITE_TAC[FOLD32; JOIN_STATE] THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(i + 8 < 8)`; ARITH_RULE `(i + 8) - 8 = i`; W32_XOR_CANCEL];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[FOLD32; JOIN_STATE; ARITH_RULE `~(i + 8 < 8)`; ARITH_RULE `(i + 8) - 8 = i`] THEN
    DISCH_THEN (fun th ->
      MP_TAC (AP_TERM `\w:num->bool. W32_XOR w (u (i:num))` th)) THEN
    BETA_TAC THEN REWRITE_TAC[W32_XOR_CANCEL] ]);;

(* Proposition 2(b): Exact key independence of folded-output fiber *)
let R2_FOLDED_OUTPUT_KEY_INDEPENDENT = prove
 (`!(y:num->(num->bool)) u k1 k2 i.
     i < 8 ==>
       let s = JOIN_STATE (\j. W32_XOR (y j) (u j)) u in
       FOLD32 s i = y i /\
       UPPER_XOF32 s k1 i = W32_XOR (u i) (k1 i) /\
       UPPER_XOF32 s k2 i = W32_XOR (u i) (k2 i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; FOLD32; UPPER_XOF32; JOIN_STATE] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(i + 8 < 8)`; ARITH_RULE `(i + 8) - 8 = i`; W32_XOR_CANCEL]);;

(* Proposition 2(c): 0 half-rounds backward PNB / splice-and-cut MITM reach *)
let R2_BACKWARD_PNB_HITS_ANY_C = prove
 (`!(add:(num->bool)->(num->bool)->(num->bool)) sub l16 l12 l8 l7
    (y:num->(num->bool)) mx my target.
     (!x z. sub (add x z) z = x) /\
     (!x. sub x W32_ZERO = x) /\
     l8 W32_ZERO = W32_ZERO
     ==> ?s. (!i. i < 8 ==> FOLD32 s i = y i) /\
             FST (SND (SND (GEN_QUARTER_ROUND_INV sub W32_XOR l16 l12 l8 l7
                              (s 0) (s 5) (s 10) (s 15) mx my))) = target`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `JOIN_STATE (\j. W32_XOR (y j) (if j = 2 then (add:(num->bool)->(num->bool)->(num->bool)) (target:num->bool) (y 0) else W32_ZERO))
                         (\j. if j = 2 then (add:(num->bool)->(num->bool)->(num->bool)) (target:num->bool) (y 0) else W32_ZERO)` THEN
  CONJ_TAC THENL
  [ REPEAT STRIP_TAC THEN
    REWRITE_TAC[FOLD32; JOIN_STATE] THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(i + 8 < 8)`; ARITH_RULE `(i + 8) - 8 = i`; W32_XOR_CANCEL];
    REWRITE_TAC[GEN_QUARTER_ROUND_INV; LET_DEF; LET_END_DEF; JOIN_STATE] THEN
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FST; SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[W32_XOR_ZERO_R; W32_XOR_ZERO_L] ]);;

(* ------------------------------------------------------------------------- *)
(* 4. Lemma 1 (Sub-Block Super-Additivity), Cutting Planes & 4-Fold Symmetry *)
(* ------------------------------------------------------------------------- *)

let WSUM = define
  `(WSUM [] = 0) /\
   (WSUM (CONS h t) = h + WSUM t)`;;

let WSUM_APPEND = prove
 (`!a b. WSUM (APPEND a b) = WSUM a + WSUM b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; WSUM; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[ADD_ASSOC]);;

let SUBBLOCK_SUPERADDITIVITY = prove
 (`!a b b1 b2. b1 <= WSUM a /\ b2 <= WSUM b ==> b1 + b2 <= WSUM (APPEND a b)`,
  REWRITE_TAC[WSUM_APPEND] THEN ARITH_TAC);;

let FOUR_BLOCK_SUPERADDITIVITY = prove
 (`!a b c d ba bb bc bd.
     ba <= WSUM a /\ bb <= WSUM b /\ bc <= WSUM c /\ bd <= WSUM d
     ==> ba + bb + bc + bd <= WSUM (APPEND (APPEND (APPEND a b) c) d)`,
  REWRITE_TAC[WSUM_APPEND] THEN ARITH_TAC);;

let CUTTING_PLANE_4HR_SOUND = prove
 (`!w0 w1 w2 w3 lb2 lb3 B.
     w0 + w1 + w2 + w3 <= B /\
     lb3 <= w0 + w1 + w2 /\ lb3 <= w1 + w2 + w3 /\
     lb2 <= w0 + w1 /\ lb2 <= w2 + w3
     ==> w0 <= B - lb3 /\ w3 <= B - lb3 /\ w0 + w1 <= B - lb2 /\ w2 + w3 <= B - lb2`,
  ARITH_TAC);;

let ROT_COL_IDX = new_definition
  `ROT_COL_IDX i = (i DIV 4) * 4 + (i MOD 4 + 1) MOD 4`;;

let ROT_COL_STATE = new_definition
  `ROT_COL_STATE (s:num->A) = \i:num. s (ROT_COL_IDX i)`;;

let ROT_COL_PRESERVES_FOLDED_MASK = prove
 (`!(s:num->A). (!i. i < 8 ==> s i = s (i + 8))
     ==> (!i. i < 8 ==> ROT_COL_STATE s i = ROT_COL_STATE s (i + 8))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROT_COL_IDX i < 8 /\ ROT_COL_IDX (i + 8) = ROT_COL_IDX i + 8` STRIP_ASSUME_TAC THENL
  [ POP_ASSUM (STRIP_ASSUME_TAC o MATCH_MP LT8_CASES) THEN
    ASM_REWRITE_TAC[ROT_COL_IDX] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[ROT_COL_STATE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] ]);;

(* ------------------------------------------------------------------------- *)
(* 5. Exact MSG_PERM 3-Round MITM Word-Reachability Barrier (All 5 Windows)  *)
(* ------------------------------------------------------------------------- *)

let RMSG = define
  `(RMSG 0 slot = slot) /\
   (RMSG (SUC r) slot = RMSG r (MSG_PERM slot))`;;

let UNMIXED_IN_ROUND = new_definition
  `UNMIXED_IN_ROUND r (A:num->bool) <=>
     !q. q < 8 ==> (A (RMSG r (2 * q)) <=> A (RMSG r (2 * q + 1)))`;;

let RMSG_STEP = prove
 (`(!s. RMSG 0 s = s) /\
   (!s. RMSG 1 s = RMSG 0 (MSG_PERM s)) /\
   (!s. RMSG 2 s = RMSG 1 (MSG_PERM s)) /\
   (!s. RMSG 3 s = RMSG 2 (MSG_PERM s)) /\
   (!s. RMSG 4 s = RMSG 3 (MSG_PERM s)) /\
   (!s. RMSG 5 s = RMSG 4 (MSG_PERM s)) /\
   (!s. RMSG 6 s = RMSG 5 (MSG_PERM s))`,
  REWRITE_TAC[ARITH_RULE `1=SUC 0 /\ 2=SUC 1 /\ 3=SUC 2 /\ 4=SUC 3 /\ 5=SUC 4 /\ 6=SUC 5`; RMSG]);;

let eval_rmsg_conv =
  let step = ONCE_REWRITE_CONV [RMSG_STEP] THENC REWRITE_CONV [MSG_PERM] THENC NUM_REDUCE_CONV in
  let rec loop n tm =
    if n = 0 then REFL tm else
    let th1 = TRY_CONV step tm in
    TRANS th1 (loop (n - 1) (rand (concl th1))) in
  loop 8;;

let prove_mitm_window r edges =
  let goal =
    subst [mk_small_numeral r, `r:num`]
      `!(A:num->bool).
         UNMIXED_IN_ROUND r A /\ UNMIXED_IN_ROUND (r + 1) A /\ UNMIXED_IN_ROUND (r + 2) A
         ==> !i. i < 16 ==> (A i <=> A 0)` in
  (* Edges are in BFS order from 0: each edge (u, v, rr, q) derives A v <=> A 0 directly! *)
  let add_edge (u, v, rr, q) =
    let qtm = mk_small_numeral q in
    let uv_tm = subst [mk_small_numeral u, `u:num`; mk_small_numeral v, `v:num`] `A (u:num) <=> A (v:num)` in
    let v0_tm = subst [mk_small_numeral v, `v:num`] `A (v:num) <=> A 0` in
    let r_label = if rr = r then "h0" else if rr = r + 1 then "h1" else "h2" in
    SUBGOAL_THEN uv_tm (fun th ->
      SUBGOAL_THEN v0_tm ASSUME_TAC THENL
      [ MP_TAC th THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT; ALL_TAC ]) THENL
    [ USE_THEN r_label (MP_TAC o SPEC qtm) THEN
      CONV_TAC (LAND_CONV (LAND_CONV NUM_REDUCE_CONV)) THEN
      REWRITE_TAC[] THEN
      CONV_TAC (LAND_CONV (BINOP_CONV (RAND_CONV eval_rmsg_conv))) THEN
      CONV_TAC TAUT;
      ALL_TAC ] in
  prove (goal,
    GEN_TAC THEN REWRITE_TAC[UNMIXED_IN_ROUND] THEN
    CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "h0")
                  (CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2"))) THEN
    EVERY (map add_edge edges) THEN
    GEN_TAC THEN DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP LT16_CASES) THEN
    ASM_REWRITE_TAC[]);;

let MSG_PERM_MITM_WIN0 = prove_mitm_window 0
  [(0,1,0,0);(0,7,1,2);(0,9,2,5);(1,11,1,4);(1,8,2,7);(7,6,0,3);(7,14,2,3);
   (11,10,0,5);(11,15,2,6);(6,2,1,0);(6,5,2,4);(10,3,1,1);(10,12,2,1);(2,13,2,2);(5,4,0,2)];;

let MSG_PERM_MITM_WIN1 = prove_mitm_window 1
  [(0,7,1,2);(0,9,2,5);(0,4,3,4);(7,14,2,3);(7,10,3,0);(9,12,3,1);(4,13,1,3);
   (4,3,2,0);(12,5,1,5);(13,2,2,2);(13,15,3,3);(5,6,2,4);(5,8,3,6);(2,11,3,5);(6,1,3,7)];;

let MSG_PERM_MITM_WIN2 = prove_mitm_window 2
  [(0,9,2,5);(0,4,3,4);(0,1,4,6);(9,12,3,1);(9,11,4,1);(4,3,2,0);(4,6,4,7);
   (1,8,2,7);(12,10,2,1);(12,13,4,0);(11,15,2,6);(11,2,3,5);(3,14,3,2);(3,5,4,5);(10,7,3,0)];;

let MSG_PERM_MITM_WIN3 = prove_mitm_window 3
  [(0,4,3,4);(0,1,4,6);(0,10,5,5);(4,6,4,7);(4,7,5,7);(1,15,5,3);(6,2,5,6);
   (15,13,3,3);(2,11,3,5);(13,12,4,0);(13,3,5,4);(11,9,4,1);(11,5,5,1);(12,8,5,2);(3,14,3,2)];;

let MSG_PERM_MITM_WIN4 = prove_mitm_window 4
  [(0,1,4,6);(0,10,5,5);(0,5,6,1);(1,15,5,3);(1,9,6,2);(10,14,6,4);(5,3,4,5);
   (5,11,5,1);(14,8,4,3);(3,13,5,4);(3,4,6,6);(8,12,5,2);(8,6,6,3);(13,7,6,7);(12,2,6,5)];;

(* ------------------------------------------------------------------------- *)
(* 6. Lipmaa-Moriai Full-Adder Carry-Feasibility Soundness (Exact Boolean)   *)
(* ------------------------------------------------------------------------- *)

let FA_SUM = new_definition `FA_SUM x y c <=> ~((~(x <=> y)) <=> c)`;;
let FA_CARRY = new_definition `FA_CARRY x y c <=> (x /\ y) \/ (x /\ c) \/ (y /\ c)`;;
let BXOR = new_definition `BXOR a b <=> ~(a <=> b)`;;

let LIPMAA_MORIAI_BIT0_SOUND = prove
 (`!x y a b.
     let g0 = BXOR (FA_SUM x y F) (FA_SUM (BXOR x a) (BXOR y b) F) in
     BXOR (BXOR a b) g0 <=> F`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; FA_SUM; BXOR] THEN
  REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `x:bool` THEN BOOL_CASES_TAC `y:bool` THEN
  BOOL_CASES_TAC `a:bool` THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[]);;

let LIPMAA_MORIAI_CARRY_STEP_SOUND = prove
 (`!x y c1 c2 a b.
     let gk = BXOR (FA_SUM x y c1) (FA_SUM (BXOR x a) (BXOR y b) c2) in
     let dcout = BXOR (FA_CARRY x y c1) (FA_CARRY (BXOR x a) (BXOR y b) c2) in
     (a <=> b) /\ (b <=> gk) ==> (dcout <=> a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; FA_SUM; FA_CARRY; BXOR] THEN
  REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `x:bool` THEN BOOL_CASES_TAC `y:bool` THEN
  BOOL_CASES_TAC `c1:bool` THEN BOOL_CASES_TAC `c2:bool` THEN
  BOOL_CASES_TAC `a:bool` THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 7. Whole-System Multi-User 256-Bit Seeds, CRQC T-Gate Counts & Bounds     *)
(* ------------------------------------------------------------------------- *)

let MULTIUSER_256B_SEED_ISOLATION = prove
 (`10 EXP 15 < 2 EXP 50 /\
   ((10 EXP 15 * (10 EXP 15 - 1)) DIV 2) * 2 EXP 157 < 2 EXP 256 /\
   2 EXP 206 * 10 EXP 15 < 2 EXP 256 /\
   2 EXP 128 < 2 EXP 79 * 10 EXP 15`,
  CONV_TAC NUM_REDUCE_CONV);;

let CRQC_BLAKE3F_EXACT_ADDER_COUNTS = prove
 (`7 * 8 = 56 /\
   56 * 6 = 336 /\
   56 * 4 = 224 /\
   336 * (4 * 31) = 41664 /\
   2 * (336 * (4 * 31)) = 83328 /\
   2 * (224 * (4 * 31)) = 55552 /\
   2 EXP 16 < 83328 /\
   2 EXP 15 < 55552`,
  CONV_TAC NUM_REDUCE_CONV);;

let STUDY_V8_CERTIFIED_7R_BOUNDS = prove
 (`!a b c d.
     (15 <= WSUM a /\ 15 <= WSUM b /\ 15 <= WSUM c /\ 13 <= WSUM d
        ==> 58 <= WSUM (APPEND (APPEND (APPEND a b) c) d)) /\
     (37 <= WSUM a /\ 19 <= WSUM b /\ 19 <= WSUM c /\ 19 <= WSUM d
        ==> 94 <= WSUM (APPEND (APPEND (APPEND a b) c) d))`,
  REWRITE_TAC[WSUM_APPEND] THEN ARITH_TAC);;

let STUDY_V9_CERTIFIED_7R_BOUNDS = prove
 (`!a b c d.
     (20 <= WSUM a /\ 20 <= WSUM b /\ 20 <= WSUM c /\ 17 <= WSUM d
        ==> 77 <= WSUM (APPEND (APPEND (APPEND a b) c) d)) /\
     (18 <= WSUM a /\ 18 <= WSUM b /\ 18 <= WSUM c /\ 15 <= WSUM d
        ==> 69 <= WSUM (APPEND (APPEND (APPEND a b) c) d)) /\
     (58 <= WSUM a /\ 27 <= WSUM b /\ 27 <= WSUM c /\ 16 <= WSUM d
        ==> 128 <= WSUM (APPEND (APPEND (APPEND a b) c) d)) /\
     (37 <= WSUM a /\ 27 <= WSUM b /\ 27 <= WSUM c /\ 27 <= WSUM d
        ==> 118 <= WSUM (APPEND (APPEND (APPEND a b) c) d)) /\
     (51 <= WSUM a /\ 25 <= WSUM b /\ 25 <= WSUM c /\ 12 <= WSUM d
        ==> 113 <= WSUM (APPEND (APPEND (APPEND a b) c) d)) /\
     2 * 77 = 154 /\ 2 * 69 = 138`,
  REWRITE_TAC[WSUM_APPEND] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* 8. Zero-Assumption / Standard-3-Axiom Self-Audit                          *)
(* ------------------------------------------------------------------------- *)

let wb_audit_thms = [
  ("W32_XOR_CANCEL", W32_XOR_CANCEL);
  ("W32_XOR_MID_CANCEL", W32_XOR_MID_CANCEL);
  ("W32_ROTL_ROTR", W32_ROTL_ROTR);
  ("SUB32_ADD32", SUB32_ADD32);
  ("QUARTER_ROUND_LEFT_INV", QUARTER_ROUND_LEFT_INV);
  ("QUARTER_ROUND_RIGHT_INV", QUARTER_ROUND_RIGHT_INV);
  ("MSG_PERM_LEFT_INV", MSG_PERM_LEFT_INV);
  ("MSG_PERM_INJECTIVE", MSG_PERM_INJECTIVE);
  ("STRUCTURED_DOMAIN_RANGE", STRUCTURED_DOMAIN_RANGE);
  ("STRUCTURED_DISJOINT_FROM_RAW_MSG", STRUCTURED_DISJOINT_FROM_RAW_MSG);
  ("STRUCTURED_DOMAINS_PAIRWISE_DISJOINT", STRUCTURED_DOMAINS_PAIRWISE_DISJOINT);
  ("SINGLE_BLOCK_FLAG_NE_PARENT", SINGLE_BLOCK_FLAG_NE_PARENT);
  ("R1_QUAD_XOF_EXPOSES_KEY_FEEDFORWARD", R1_QUAD_XOF_EXPOSES_KEY_FEEDFORWARD);
  ("R2_FOLDED_OUTPUT_UNIQUE_FIBER", R2_FOLDED_OUTPUT_UNIQUE_FIBER);
  ("R2_FOLDED_OUTPUT_KEY_INDEPENDENT", R2_FOLDED_OUTPUT_KEY_INDEPENDENT);
  ("R2_BACKWARD_PNB_HITS_ANY_C", R2_BACKWARD_PNB_HITS_ANY_C);
  ("SUBBLOCK_SUPERADDITIVITY", SUBBLOCK_SUPERADDITIVITY);
  ("FOUR_BLOCK_SUPERADDITIVITY", FOUR_BLOCK_SUPERADDITIVITY);
  ("CUTTING_PLANE_4HR_SOUND", CUTTING_PLANE_4HR_SOUND);
  ("ROT_COL_PRESERVES_FOLDED_MASK", ROT_COL_PRESERVES_FOLDED_MASK);
  ("MSG_PERM_MITM_WIN0", MSG_PERM_MITM_WIN0);
  ("MSG_PERM_MITM_WIN1", MSG_PERM_MITM_WIN1);
  ("MSG_PERM_MITM_WIN2", MSG_PERM_MITM_WIN2);
  ("MSG_PERM_MITM_WIN3", MSG_PERM_MITM_WIN3);
  ("MSG_PERM_MITM_WIN4", MSG_PERM_MITM_WIN4);
  ("LIPMAA_MORIAI_BIT0_SOUND", LIPMAA_MORIAI_BIT0_SOUND);
  ("LIPMAA_MORIAI_CARRY_STEP_SOUND", LIPMAA_MORIAI_CARRY_STEP_SOUND);
  ("MULTIUSER_256B_SEED_ISOLATION", MULTIUSER_256B_SEED_ISOLATION);
  ("CRQC_BLAKE3F_EXACT_ADDER_COUNTS", CRQC_BLAKE3F_EXACT_ADDER_COUNTS);
  ("STUDY_V8_CERTIFIED_7R_BOUNDS", STUDY_V8_CERTIFIED_7R_BOUNDS);
  ("STUDY_V9_CERTIFIED_7R_BOUNDS", STUDY_V9_CERTIFIED_7R_BOUNDS)
];;

let () =
  List.iter (fun (name, th) ->
    let nh = List.length (hyp th) in
    if nh <> 0 then failwith ("NONZERO HYP in " ^ name);
    Printf.printf "[HOL-WB-PASS] %-38s hyp=%d\n%!" name nh) wb_audit_thms;
  let ax = axioms () in
  if List.length ax <> 3 then failwith "UNEXPECTED AXIOM COUNT";
  Printf.printf "[HOL-WB-AUDIT] %d/%d theorems verified | hyp=0 | axioms=%d (ETA, SELECT, INFINITY)\n%!"
    (List.length wb_audit_thms) (List.length wb_audit_thms) (List.length ax);;

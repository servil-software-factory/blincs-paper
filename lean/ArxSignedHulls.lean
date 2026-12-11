/-
  ArxSignedHulls.lean — Machine-Checked Lean 4.34.1 Algebraic Proofs
  for "When Trails Align: Exact Signed Linear Hulls, Coherent Interference,
  and Coupled-Carry Ghost Trails in Symmetric Primitives"

  Zero `sorry`, zero `native_decide`, pure Lean 4.34.1 core (no Mathlib).
-/

namespace ArxSignedHulls

def sgn (b : Bool) : Int := if b then -1 else 1

def maj3 (x y c : Bool) : Bool := (x && y) || (c && (x ^^ y))

def wallenBitSign (a b g : Bool) : Int :=
  if (a ^^ g) && (b ^^ g) then -1 else 1

theorem sgn_xor (x y : Bool) : sgn (x ^^ y) = sgn x * sgn y := by
  cases x <;> cases y <;> rfl

theorem sgn_not (x : Bool) : sgn (!x) = - sgn x := by
  cases x <;> rfl

/-! ## 1. Bit-level Wallén Step and Full n-Bit Inductive Wallén Theorem -/

/-- Exact 1-bit Walsh sum over (x, y) ∈ {0,1}² with incoming carry c and carry-out mask u. -/
def wallenBitSum (a b g u c : Bool) : Int :=
  let t (x y : Bool) : Int :=
    sgn ((a && x) ^^ (b && y) ^^ (g && (x ^^ y ^^ c)) ^^ (u && maj3 x y c))
  t false false + t false true + t true false + t true true

/-- Closed-form 1-bit Wallén step factor (unnormalized, scaled by 4). -/
def wallenBitFactor (a b g u : Bool) : Int :=
  if u then 2 * wallenBitSign a b g
  else if (a == g) && (b == g) then 4 else 0

/-- Theorem 1 (bit-level step): exact 32-case identity for both u=false and u=true. -/
theorem wallen_signed_step_exact (a b g u c : Bool) :
    wallenBitSum a b g u c = wallenBitFactor a b g u * sgn ((u ^^ a ^^ b ^^ g) && c) := by
  cases a <;> cases b <;> cases g <;> cases u <;> cases c <;> rfl

theorem wallenBitSign_neg_iff (a b g : Bool) :
    wallenBitSign a b g = -1 ↔ ((a ^^ g) = true ∧ (b ^^ g) = true) := by
  cases a <;> cases b <;> cases g <;> decide

theorem coherent_extension_positive (a b g : Bool) (h : a = g ∨ b = g) :
    wallenBitSign a b g = 1 := by
  cases a <;> cases b <;> cases g <;> cases h <;> first | rfl | contradiction

/-- Exact unnormalized n-bit modular-addition Walsh sum over all (x, y) ∈ {0,1}ⁿ
    (masks listed LSB-first: head is bit 0, tail is bits 1..n-1), with outgoing top
    carry mask `u_top` (false for mod 2ⁿ) and incoming carry `c_in` (false for c₀=0). -/
def exactNBitWalsh : List (Bool × Bool × Bool) → Bool → Bool → Int
  | [], u_top, c_in => sgn (u_top && c_in)
  | (a, b, g) :: rest, u_top, c_in =>
      let term (x y : Bool) : Int :=
        sgn ((a && x) ^^ (b && y) ^^ (g && (x ^^ y ^^ c_in))) *
        exactNBitWalsh rest u_top (maj3 x y c_in)
      term false false + term false true + term true false + term true true

/-- Closed-form n-bit Wallén recurrence (computing carry mask from MSB down to LSB):
    returns `(unnormalized_walsh_sum, carry_mask_into_bit0)`. -/
def wallenNBitRec : List (Bool × Bool × Bool) → Bool → (Int × Bool)
  | [], u_top => (1, u_top)
  | (a, b, g) :: rest, u_top =>
      let (f_rest, u_here) := wallenNBitRec rest u_top
      (f_rest * wallenBitFactor a b g u_here, u_here ^^ a ^^ b ^^ g)

/-- FULL n-BIT INDUCTIVE WALLÉN THEOREM (Theorem 1 for ALL n : Nat):
    For every bit-width n = masks.length, every top carry mask u_top, and every incoming
    carry c_in, the exact brute-force sum over all 4ⁿ pairs (x, y) equals the Wallén
    signed product times (-1)^{u_in ∧ c_in}. -/
theorem wallen_nbit_walsh_exact (masks : List (Bool × Bool × Bool)) (u_top c_in : Bool) :
    exactNBitWalsh masks u_top c_in =
      (wallenNBitRec masks u_top).1 * sgn ((wallenNBitRec masks u_top).2 && c_in) := by
  induction masks generalizing c_in with
  | nil =>
      simp [exactNBitWalsh, wallenNBitRec]
  | cons hd rest ih =>
      rcases hd with ⟨a, b, g⟩
      simp only [exactNBitWalsh, wallenNBitRec]
      rw [ih (maj3 false false c_in), ih (maj3 false true c_in),
          ih (maj3 true false c_in), ih (maj3 true true c_in)]
      generalize (wallenNBitRec rest u_top).1 = f_rest
      generalize (wallenNBitRec rest u_top).2 = u_here
      have hstep := wallen_signed_step_exact a b g u_here c_in
      unfold wallenBitSum at hstep
      have hfactor : ∀ x y : Bool,
          sgn ((a && x) ^^ (b && y) ^^ (g && (x ^^ y ^^ c_in))) *
          (f_rest * sgn (u_here && maj3 x y c_in)) =
          f_rest * sgn ((a && x) ^^ (b && y) ^^ (g && (x ^^ y ^^ c_in)) ^^ (u_here && maj3 x y c_in)) := by
        intro x y
        rw [Int.mul_left_comm, ← sgn_xor]
      rw [hfactor false false, hfactor false true, hfactor true false, hfactor true true]
      have hdist :
          f_rest * sgn ((a && false) ^^ (b && false) ^^ (g && (false ^^ false ^^ c_in)) ^^ (u_here && maj3 false false c_in)) +
          f_rest * sgn ((a && false) ^^ (b && true)  ^^ (g && (false ^^ true  ^^ c_in)) ^^ (u_here && maj3 false true  c_in)) +
          f_rest * sgn ((a && true)  ^^ (b && false) ^^ (g && (true  ^^ false ^^ c_in)) ^^ (u_here && maj3 true  false c_in)) +
          f_rest * sgn ((a && true)  ^^ (b && true)  ^^ (g && (true  ^^ true  ^^ c_in)) ^^ (u_here && maj3 true  true  c_in)) =
          f_rest * (
            sgn ((a && false) ^^ (b && false) ^^ (g && (false ^^ false ^^ c_in)) ^^ (u_here && maj3 false false c_in)) +
            sgn ((a && false) ^^ (b && true)  ^^ (g && (false ^^ true  ^^ c_in)) ^^ (u_here && maj3 false true  c_in)) +
            sgn ((a && true)  ^^ (b && false) ^^ (g && (true  ^^ false ^^ c_in)) ^^ (u_here && maj3 true  false c_in)) +
            sgn ((a && true)  ^^ (b && true)  ^^ (g && (true  ^^ true  ^^ c_in)) ^^ (u_here && maj3 true  true  c_in))) := by
        rw [Int.mul_add, Int.mul_add, Int.mul_add]
      rw [hdist, hstep, Int.mul_assoc]

/-- Corollary for standard n-bit modular addition (c₀ = 0, no overflow mask u_top = false): -/
theorem wallen_mod2n_exact (masks : List (Bool × Bool × Bool)) :
    exactNBitWalsh masks false false = (wallenNBitRec masks false).1 := by
  have h := wallen_nbit_walsh_exact masks false false
  simp [sgn] at h
  exact h

/-! ## 2. Generalized LSB Carry-Fork Sign-Reversing Involution (Exact IFF Law) -/

/-- Combined bit-0 Wallén sign of two chained additions:
      c₁ = c + d₁  with bit-0 masks (a₁, b₁; μ)
      c₂ = c₁ + d₂ with bit-0 masks (μ ⊕ tap₀, b₃; g₃)
    where `tap₀` is any fixed external XOR/rotate branch mask on bit 0 of c₁. -/
def chainedAddBit0Sign (a1 b1 b3 g3 tap0 mu : Bool) : Int :=
  wallenBitSign a1 b1 mu * wallenBitSign (mu ^^ tap0) b3 g3

/-- Exact generalized iff law (Theorem 2, bit-0 kernel):
    Flipping μ ↦ !μ reverses the combined bit-0 sign IF AND ONLY IF
    (a₁ ⊕ b₁ ⊕ b₃ ⊕ g₃) = false, regardless of the fixed external tap `tap₀`. -/
theorem generalized_lsb_carry_fork_iff (a1 b1 b3 g3 tap0 mu : Bool) :
    chainedAddBit0Sign a1 b1 b3 g3 tap0 (!mu) = - chainedAddBit0Sign a1 b1 b3 g3 tap0 mu ↔
      (a1 ^^ b1 ^^ b3 ^^ g3) = false := by
  cases a1 <;> cases b1 <;> cases b3 <;> cases g3 <;> cases tap0 <;> cases mu <;> decide

/-- Constructive involution breaking: when (a₁ ⊕ b₁ ⊕ b₃ ⊕ g₃) = true, flipping μ
    PRESERVES the combined sign so both bit-0 branches add constructively (±2). -/
theorem active_bit0_breaks_involution (a1 b1 b3 g3 tap0 mu : Bool)
    (h : (a1 ^^ b1 ^^ b3 ^^ g3) = true) :
    chainedAddBit0Sign a1 b1 b3 g3 tap0 (!mu) = chainedAddBit0Sign a1 b1 b3 g3 tap0 mu := by
  cases a1 <;> cases b1 <;> cases b3 <;> cases g3 <;> cases tap0 <;> cases mu <;> first | rfl | contradiction

/-- Direct value-space check: carry XOR into bit 1 of c₁=c+d₁, c₂=c₁+d₂ is Maj₃. -/
def carrySumBit1 (c0 d10 d20 : Bool) : Bool :=
  (c0 && d10) ^^ ((c0 ^^ d10) && d20)

theorem carrySumBit1_eq_maj3 (c0 d10 d20 : Bool) :
    carrySumBit1 c0 d10 d20 = maj3 c0 d10 d20 := by
  cases c0 <;> cases d10 <;> cases d20 <;> rfl

theorem chained_carry_bit1_balanced :
    (sgn (carrySumBit1 false false false) + sgn (carrySumBit1 false false true) +
     sgn (carrySumBit1 false true  false) + sgn (carrySumBit1 false true  true) +
     sgn (carrySumBit1 true  false false) + sgn (carrySumBit1 true  false true) +
     sgn (carrySumBit1 true  true  false) + sgn (carrySumBit1 true  true  true)) = 0 := by
  rfl

/-! ## 3. Genuine Finite-Trail-Space Involution Zero-Sum Theorem (Via List.Perm) -/

private theorem intListSum_perm {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem intListSum_map_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map (fun x => - f x)).sum = - (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem map_invol_perm {α : Type} (l : List α) (ι : α → α)
    (h_nodup : l.Nodup)
    (h_invol : ∀ x, ι (ι x) = x)
    (h_closed : ∀ x ∈ l, ι x ∈ l) :
    (l.map ι).Perm l := by
  have h_inj : ∀ x y, ι x = ι y → x = y := by
    intro x y hxy
    have := congrArg ι hxy
    simpa [h_invol] using this
  have h_nodup_map : (l.map ι).Nodup :=
    List.Pairwise.map ι (fun {a b} hab heq => hab (h_inj a b heq)) h_nodup
  rw [List.perm_ext_iff_of_nodup h_nodup_map h_nodup]
  intro y
  constructor
  · intro hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact h_closed x hx
  · intro hy
    refine List.mem_map.mpr ⟨ι y, h_closed y hy, h_invol y⟩

/-- GENUINE FINITE-TRAIL-SPACE SIGN-REVERSING INVOLUTION THEOREM:
    For ANY trail type `τ`, ANY duplicate-free finite set of trails `trails : List τ`,
    ANY trail weight `wt : τ → Nat` and trail sign `tsgn : τ → Int`, and ANY involution
    `ι : τ → τ` that maps `trails` into `trails`, preserves weight, and reverses sign,
    the exact scaled signed hull sum `∑_{t ∈ trails} tsgn(t) · 2^{w_max - wt(t)}` equals 0.
    Proved by genuine bijection reindexing (`S = -S ⇒ S = 0`), with ZERO tautologies. -/
theorem involution_hull_sum_zero {τ : Type} (trails : List τ)
    (wt : τ → Nat) (tsgn : τ → Int) (w_max : Nat) (ι : τ → τ)
    (h_nodup : trails.Nodup)
    (h_le : ∀ t ∈ trails, wt t ≤ w_max)
    (h_invol : ∀ t, ι (ι t) = t)
    (h_closed : ∀ t ∈ trails, ι t ∈ trails)
    (h_wt : ∀ t ∈ trails, wt (ι t) = wt t)
    (h_sgn : ∀ t ∈ trails, tsgn (ι t) = - tsgn t) :
    (trails.map (fun t => tsgn t * ((2 ^ (w_max - wt t) : Nat) : Int))).sum = 0 := by
  have _ := h_le
  let val : τ → Int := fun t => tsgn t * ((2 ^ (w_max - wt t) : Nat) : Int)
  have hperm : (trails.map ι).Perm trails := map_invol_perm trails ι h_nodup h_invol h_closed
  have hsum_eq : ((trails.map ι).map val).sum = (trails.map val).sum :=
    intListSum_perm (hperm.map val)
  have hmap_neg : (trails.map ι).map val = trails.map (fun t => - val t) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, val, h_wt t ht, h_sgn t ht, Int.neg_mul]
  rw [hmap_neg, intListSum_map_neg] at hsum_eq
  change (trails.map val).sum = 0
  omega

/-! ## 4. Exact SHA-256 Ch, Maj, and Constant-Addition Walsh Identities -/

def chWalshSum (ae af ag : Bool) : Int :=
  let t (e f g : Bool) : Int :=
    sgn ((ae && e) ^^ (af && f) ^^ (ag && g) ^^ ((e && f) ^^ ((!e) && g)))
  t false false false + t false false true + t false true false + t false true true +
  t true  false false + t true  false true + t true  true false + t true  true true

theorem sha256_ch_walsh_exact (ae af ag : Bool) :
    chWalshSum ae af ag =
      if (af ^^ ag) then (if (ae && af) then -4 else 4) else 0 := by
  cases ae <;> cases af <;> cases ag <;> rfl

def majWalshSum (aa ab ac : Bool) : Int :=
  let t (a b c : Bool) : Int :=
    sgn ((aa && a) ^^ (ab && b) ^^ (ac && c) ^^ maj3 a b c)
  t false false false + t false false true + t false true false + t false true true +
  t true  false false + t true  false true + t true  true false + t true  true true

theorem sha256_maj_walsh_exact (aa ab ac : Bool) :
    majWalshSum aa ab ac =
      if (aa ^^ ab ^^ ac) then (if (aa && ab && ac) then -4 else 4) else 0 := by
  cases aa <;> cases ab <;> cases ac <;> rfl

/-- Exact 1-bit constant-addition Fourier inversion identity (Proposition 1):
    ∑_{b ∈ {0,1}} (-1)^{b ∧ k} · ∑_{y ∈ {0,1}} (-1)^{b ∧ y} · f(y) = 2 · f(k). -/
theorem const_add_walsh_bit (k : Bool) (f : Bool → Int) :
    (sgn (false && k) * (sgn (false && false) * f false + sgn (false && true) * f true) +
     sgn (true  && k) * (sgn (true  && false) * f false + sgn (true  && true) * f true)) =
    2 * f k := by
  cases k <;> simp [sgn] <;> omega

/-! ## 5. Axiom Audit -/
#print axioms wallen_signed_step_exact
#print axioms wallen_nbit_walsh_exact
#print axioms wallen_mod2n_exact
#print axioms wallenBitSign_neg_iff
#print axioms coherent_extension_positive
#print axioms generalized_lsb_carry_fork_iff
#print axioms active_bit0_breaks_involution
#print axioms carrySumBit1_eq_maj3
#print axioms chained_carry_bit1_balanced
#print axioms involution_hull_sum_zero
#print axioms sha256_ch_walsh_exact
#print axioms sha256_maj_walsh_exact
#print axioms const_add_walsh_bit

end ArxSignedHulls

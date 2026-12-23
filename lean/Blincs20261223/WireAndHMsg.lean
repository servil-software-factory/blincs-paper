import Blincs20261223.ShapeAndTweaks

/-!
Blincs20261223.WireAndHMsg — Formal Verification of BLINCS Wire Framing, `Parse(X)`,
3-Call `H_MSG`, Grinding Invariance, and Appendix C `AuditKey` (locked 2026-12-23)

Proves (Mathlib-free, Lean 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only):
  1. `ctxFrame` injectivity (`0x00 || u8(|ctx|) || ctx || M`, `|ctx| ≤ 255`) and `meta8 || ctxFrame` injectivity.
  2. Zero-bit-unpacking `Parse(X)` (`x_i = X[i]`, `J = u64_le(X[16:24)) % 2^H`, `8 ≤ H ≤ 40`):
     exact bit budget (`128 + H ≤ 168 < 256`), bounds (`x_i < 256`, `J < 2^H`), and disjoint byte-slice independence.
  3. `DeriveKeys` (`0xE:4/1/0`) & 3-call `HPRF` (`0x3` -> raw `H_SALT` -> `0x2`) domain separation
     and `shape4` binding.
  4. 3-call `H_MSG` (`0xC K_msg -> keyed_hash(K_msg, ctxFrame) -> 0x1 X`):
     - `R[28:32)` grinding invariance (constant `(K_msg, D)` across `rSlot` trials),
     - exact collision decomposition (`0x1` / `keyed_hash(K_msg)` / `0xC` binding `(r28, shape4, root)`),
     - `r_0 ⊕ ctr` exact bijection on `BitVec 32` for fixed `ctr`.
  5. Appendix C `AuditKey` (`0xE:2`/`0xE:3`):
     - 64-bit `(device_id [24b] || count [40b])` round-trip, injectivity, and rejection of `device_id = 0` / `count = 2^40 - 1`,
     - 8-byte XOR mask round-trip,
     - 6-branch `classifyAudit` exact characterization & precedence.
-/

namespace Blincs20261223.WireAndHMsg

open Blincs20261223.ShapeAndTweaks

/-! ### Part 1: `ctxFrame` & `meta8 || ctxFrame` Injectivity -/

/-- Normative context framing `0x00 || u8(|ctx|) || ctx || msg` (`|ctx| ≤ 255`). -/
def ctxFrame (ctx msg : List UInt8) : List UInt8 :=
  (0 : UInt8) :: UInt8.ofNat ctx.length :: (ctx ++ msg)

private theorem list_append_eq_of_len_eq {α : Type} :
    ∀ (a1 a2 b1 b2 : List α), a1.length = a2.length → a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, b1, b2, hlen, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have ⟨hxs, hbs⟩ := list_append_eq_of_len_eq xs ys b1 b2 (by simp at hlen; omega) h.2
    exact ⟨by rw [h.1, hxs], hbs⟩

theorem ctxFrame_injective {ctx1 msg1 ctx2 msg2 : List UInt8}
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (heq : ctxFrame ctx1 msg1 = ctxFrame ctx2 msg2) :
    ctx1 = ctx2 ∧ msg1 = msg2 := by
  unfold ctxFrame at heq
  injection heq with _ htail
  injection htail with hlenByte happ
  have hlen : ctx1.length = ctx2.length := by
    have hval := congrArg UInt8.toNat hlenByte
    simp [UInt8.toNat_ofNat'] at hval
    omega
  exact list_append_eq_of_len_eq ctx1 ctx2 msg1 msg2 hlen happ

/-- `meta8 || ctxFrame(ctx, msg)` is injective for fixed 8-byte `meta8` and `|ctx| ≤ 255`. -/
theorem meta8_ctxFrame_injective {m1 ctx1 msg1 m2 ctx2 msg2 : List UInt8}
    (hm1 : m1.length = 8) (hm2 : m2.length = 8)
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (heq : m1 ++ ctxFrame ctx1 msg1 = m2 ++ ctxFrame ctx2 msg2) :
    m1 = m2 ∧ ctx1 = ctx2 ∧ msg1 = msg2 := by
  have ⟨hm, hcf⟩ := list_append_eq_of_len_eq m1 m2 _ _ (by omega) heq
  have ⟨hc, hmsg⟩ := ctxFrame_injective hc1 hc2 hcf
  exact ⟨hm, hc, hmsg⟩

/-! ### Part 2: Zero-Bit-Unpacking `Parse(X)` (`k = 16, a = 8`, `8 ≤ H ≤ 40`) -/

/-- 32-byte finalized digest `X` represented as `Fin 32 → UInt8`. -/
abbrev Digest32 := Fin 32 → UInt8

def le64At16 (X : Digest32) : Nat :=
  (X ⟨16, by decide⟩).toNat
  + (X ⟨17, by decide⟩).toNat * 2 ^ 8
  + (X ⟨18, by decide⟩).toNat * 2 ^ 16
  + (X ⟨19, by decide⟩).toNat * 2 ^ 24
  + (X ⟨20, by decide⟩).toNat * 2 ^ 32
  + (X ⟨21, by decide⟩).toNat * 2 ^ 40
  + (X ⟨22, by decide⟩).toNat * 2 ^ 48
  + (X ⟨23, by decide⟩).toNat * 2 ^ 56

/-- Locked 2026-12-23 `Parse(X)`: `x_i = X[i]` (zero bit-unpacking) and `J = u64_le(X[16:24)) % 2^H`. -/
def parseX (H : Nat) (X : Digest32) : (Fin 16 → Nat) × Nat :=
  (fun i => (X ⟨i.val, by omega⟩).toNat, le64At16 X % 2 ^ H)

theorem parseX_bit_budget (H : Nat) (hH : H ≤ 40) :
    16 * 8 + H ≤ 168 ∧ 168 < 256 := by
  omega

theorem parseX_bounds (H : Nat) (X : Digest32) :
    (∀ i : Fin 16, (parseX H X).1 i < 256) ∧ (parseX H X).2 < 2 ^ H := by
  refine ⟨fun i => (X ⟨i.val, by omega⟩).toNat_lt, Nat.mod_lt _ (Nat.two_pow_pos H)⟩

/-- Byte-slice independence: changing `X[16:32)` preserves all 16 FORS indices,
    and changing `X[0:16)` or `X[24:32)` preserves the hypertree slot `J`. -/
theorem parseX_disjoint_slices (H : Nat) (X X' : Digest32) :
    ((∀ i : Fin 32, i.val < 16 → X i = X' i) → (parseX H X).1 = (parseX H X').1) ∧
    ((∀ i : Fin 32, 16 ≤ i.val ∧ i.val < 24 → X i = X' i) → (parseX H X).2 = (parseX H X').2) := by
  constructor
  · intro h
    funext i
    dsimp only [parseX]
    rw [h ⟨i.val, by omega⟩ i.isLt]
  · intro h
    dsimp only [parseX, le64At16]
    rw [h ⟨16, by decide⟩ (by decide), h ⟨17, by decide⟩ (by decide),
        h ⟨18, by decide⟩ (by decide), h ⟨19, by decide⟩ (by decide),
        h ⟨20, by decide⟩ (by decide), h ⟨21, by decide⟩ (by decide),
        h ⟨22, by decide⟩ (by decide), h ⟨23, by decide⟩ (by decide)]

/-! ### Part 3: `DeriveKeys` (`0xE:4/1/0`) & 3-Call `HPRF` (`0x3`/`0x2`) Structural Lemmas -/

/-- All 9 BLINCS KDF/H_MSG/HPRF/AuditKey tweaks (`0xE:0..4`, `0x1:0`, `0x2:0`, `0x3:0`, `0xC:0`). -/
def allKdfTweaks : Fin 9 → Nat
  | ⟨0, _⟩ => tKdf 0xE 0
  | ⟨1, _⟩ => tKdf 0xE 1
  | ⟨2, _⟩ => tKdf 0xE 2
  | ⟨3, _⟩ => tKdf 0xE 3
  | ⟨4, _⟩ => tKdf 0xE 4
  | ⟨5, _⟩ => tKdf 0x1 0
  | ⟨6, _⟩ => tKdf 0x2 0
  | ⟨7, _⟩ => tKdf 0x3 0
  | ⟨8, _⟩ => tKdf 0xC 0

/-- All 36 unordered pairs among the 9 `DeriveKeys` (`0xE:4/1/0`), `AuditKey` (`0xE:2/3`),
    `HPRF` (`0x3:0`, `0x2:0`), and `H_MSG` (`0xC:0`, `0x1:0`) tweaks are pairwise distinct. -/
theorem deriveKeys_hprf_hmsg_tweaks_pairwise_distinct :
    ∀ i j : Fin 9, i ≠ j → allKdfTweaks i ≠ allKdfTweaks j := by
  decide

/-- `DeriveKeys` input-encoding injectivity: distinct valid `VKShape` headers encode to
    distinct 4-byte `shape4` inputs fed to `0xE:4` (`P`) and appended to `0xE:1`/`0xE:0`. -/
theorem deriveKeys_shape_binding {s1 s2 : VKShape}
    (h1 : s1.Valid) (h2 : s2.Valid) (hne : s1 ≠ s2) :
    packShape4 s1 ≠ packShape4 s2 := by
  intro heq
  exact hne (packShape4_injective s1 s2 h1 h2 heq)

/-- Abstract 3-call `HPRF` (`0x3 K_in -> keyed_hash(K_in, meta8 || ctxFrame) -> 0x2 out32`). -/
structure HPrfOracles (Opt KIn Dig Out32 : Type) where
  h0x3 : Opt → KIn
  hRaw : KIn → List UInt8 → Dig
  h0x2 : Dig → Opt → Out32

def hprfEval {Opt KIn Dig Out32 : Type}
    (O : HPrfOracles Opt KIn Dig Out32)
    (opt : Opt) (meta8 ctx msg : List UInt8) : Out32 :=
  let kin := O.h0x3 opt
  let ds  := O.hRaw kin (meta8 ++ ctxFrame ctx msg)
  O.h0x2 ds opt

/-- Single-key `HPRF` collision dichotomy: two distinct `(opt, meta8, ctx, msg)` tuples
    (`|meta8| = 8`, `|ctx| ≤ 255`) yielding the same `out32` produce either a `0x2` collision
    or a same-key `keyed_hash(K_in, ·)` collision on distinct `meta8 || ctxFrame` inputs. -/
theorem hprf_collision_dichotomy {Opt KIn Dig Out32 : Type}
    [DecidableEq Opt] [DecidableEq Dig]
    (O : HPrfOracles Opt KIn Dig Out32)
    (opt1 opt2 : Opt) (m1 m2 ctx1 msg1 ctx2 msg2 : List UInt8)
    (hm1 : m1.length = 8) (hm2 : m2.length = 8)
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (hne : (opt1, m1, ctx1, msg1) ≠ (opt2, m2, ctx2, msg2))
    (heq : hprfEval O opt1 m1 ctx1 msg1 = hprfEval O opt2 m2 ctx2 msg2) :
    (∃ d1 d2 o1 o2, (d1, o1) ≠ (d2, o2) ∧ O.h0x2 d1 o1 = O.h0x2 d2 o2) ∨
    (∃ k f1 f2, f1 ≠ f2 ∧ O.hRaw k f1 = O.hRaw k f2) := by
  let kin1 := O.h0x3 opt1
  let kin2 := O.h0x3 opt2
  let d1   := O.hRaw kin1 (m1 ++ ctxFrame ctx1 msg1)
  let d2   := O.hRaw kin2 (m2 ++ ctxFrame ctx2 msg2)
  by_cases h2 : (d1, opt1) = (d2, opt2)
  · have hd : d1 = d2 := congrArg Prod.fst h2
    have ho : opt1 = opt2 := congrArg Prod.snd h2
    have hkin : kin1 = kin2 := by dsimp only [kin1, kin2]; rw [ho]
    have hpay_ne : m1 ++ ctxFrame ctx1 msg1 ≠ m2 ++ ctxFrame ctx2 msg2 := by
      intro hpay
      have ⟨hm, hc, hmsg⟩ := meta8_ctxFrame_injective hm1 hm2 hc1 hc2 hpay
      apply hne; rw [ho, hm, hc, hmsg]
    exact Or.inr ⟨kin1, m1 ++ ctxFrame ctx1 msg1, m2 ++ ctxFrame ctx2 msg2, hpay_ne,
      by dsimp only [d1, d2] at hd; rwa [← hkin] at hd⟩
  · exact Or.inl ⟨d1, d2, opt1, opt2, h2, heq⟩

/-! ### Part 4: 3-Call `H_MSG` Collision Dichotomy & `R[28:32)` Grinding Invariance -/

structure HMsgOracles (R28 RSlot S4 Root KMsg Dig XOut : Type) where
  h0xC : R28 → S4 → Root → KMsg
  hRaw : KMsg → List UInt8 → Dig
  h0x1 : Dig → R28 → RSlot → XOut

def hMsgPrepare {R28 RSlot S4 Root KMsg Dig XOut : Type}
    (O : HMsgOracles R28 RSlot S4 Root KMsg Dig XOut)
    (r28 : R28) (s4 : S4) (root : Root) (ctx msg : List UInt8) : KMsg × Dig :=
  let km := O.h0xC r28 s4 root
  (km, O.hRaw km (ctxFrame ctx msg))

def hMsgEval {R28 RSlot S4 Root KMsg Dig XOut : Type}
    (O : HMsgOracles R28 RSlot S4 Root KMsg Dig XOut)
    (r28 : R28) (rSlot : RSlot) (s4 : S4) (root : Root) (ctx msg : List UInt8) : XOut :=
  let (_, d) := hMsgPrepare O r28 s4 root ctx msg
  O.h0x1 d r28 rSlot

/-- `R[28:32)` grinding invariance: varying `rSlot` never alters `(K_msg, D)`,
    so every Epoch-Pinned / `SlotFilter` trial costs only 1 `0x1` compression. -/
theorem hMsg_grind_invariance {R28 RSlot S4 Root KMsg Dig XOut : Type}
    (O : HMsgOracles R28 RSlot S4 Root KMsg Dig XOut)
    (r28 : R28) (rSlot1 rSlot2 : RSlot) (s4 : S4) (root : Root) (ctx msg : List UInt8) :
    hMsgEval O r28 rSlot1 s4 root ctx msg = O.h0x1 (hMsgPrepare O r28 s4 root ctx msg).2 r28 rSlot1 ∧
    hMsgEval O r28 rSlot2 s4 root ctx msg = O.h0x1 (hMsgPrepare O r28 s4 root ctx msg).2 r28 rSlot2 :=
  ⟨rfl, rfl⟩

/-- Exact collision classification for BLINCS 3-call `H_MSG` (varying `(shape4, root)` under a shared oracle). -/
inductive HMsgCollision {R28 RSlot S4 Root KMsg Dig XOut : Type}
    (O : HMsgOracles R28 RSlot S4 Root KMsg Dig XOut) : Prop where
  | col0x1 (d1 d2 : Dig) (r1 r2 : R28) (s1 s2 : RSlot)
      (hne : (d1, r1, s1) ≠ (d2, r2, s2))
      (heq : O.h0x1 d1 r1 s1 = O.h0x1 d2 r2 s2)
  | colRawSameKey (k : KMsg) (f1 f2 : List UInt8)
      (hne : f1 ≠ f2) (heq : O.hRaw k f1 = O.hRaw k f2)
  | colRawCrossKey (k1 k2 : KMsg) (f1 f2 : List UInt8)
      (hne : k1 ≠ k2) (heq : O.hRaw k1 f1 = O.hRaw k2 f2)
  | col0xC (r1 r2 : R28) (s4_1 s4_2 : S4) (rt1 rt2 : Root)
      (hne : (r1, s4_1, rt1) ≠ (r2, s4_2, rt2))
      (heq : O.h0xC r1 s4_1 rt1 = O.h0xC r2 s4_2 rt2)

/-- **Single-Key 3-Call `H_MSG` Collision Dichotomy:**
    At a fixed verifying key `(s4, root)`, any distinct `(r28, rSlot, ctx, msg)` producing `X = X'`
    yields EITHER a `0x1` collision OR a same-key `keyed_hash(K_msg, ·)` (`eTCR`) collision! -/
theorem hMsg_singleKey_collision_dichotomy {R28 RSlot S4 Root KMsg Dig XOut : Type}
    [DecidableEq R28] [DecidableEq RSlot] [DecidableEq Dig]
    (O : HMsgOracles R28 RSlot S4 Root KMsg Dig XOut)
    (s4 : S4) (rt : Root)
    (r1 r2 : R28) (sl1 sl2 : RSlot) (ctx1 msg1 ctx2 msg2 : List UInt8)
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (hne : (r1, sl1, ctx1, msg1) ≠ (r2, sl2, ctx2, msg2))
    (heq : hMsgEval O r1 sl1 s4 rt ctx1 msg1 = hMsgEval O r2 sl2 s4 rt ctx2 msg2) :
    (∃ d1 d2 a1 a2 b1 b2, (d1, a1, b1) ≠ (d2, a2, b2) ∧ O.h0x1 d1 a1 b1 = O.h0x1 d2 a2 b2) ∨
    (∃ k f1 f2, f1 ≠ f2 ∧ O.hRaw k f1 = O.hRaw k f2) := by
  let km1 := O.h0xC r1 s4 rt
  let km2 := O.h0xC r2 s4 rt
  let d1  := O.hRaw km1 (ctxFrame ctx1 msg1)
  let d2  := O.hRaw km2 (ctxFrame ctx2 msg2)
  by_cases h1 : (d1, r1, sl1) = (d2, r2, sl2)
  · have hd  : d1 = d2   := congrArg (fun t => t.1) h1
    have hr  : r1 = r2   := congrArg (fun t => t.2.1) h1
    have hsl : sl1 = sl2 := congrArg (fun t => t.2.2) h1
    have hkm : km1 = km2 := by dsimp only [km1, km2]; rw [hr]
    have hcf_ne : ctxFrame ctx1 msg1 ≠ ctxFrame ctx2 msg2 := by
      intro hcf
      have ⟨hc, hm⟩ := ctxFrame_injective hc1 hc2 hcf
      apply hne; rw [hr, hsl, hc, hm]
    exact Or.inr ⟨km1, ctxFrame ctx1 msg1, ctxFrame ctx2 msg2, hcf_ne,
      by dsimp only [d1, d2] at hd; rwa [← hkm] at hd⟩
  · exact Or.inl ⟨d1, d2, r1, r2, sl1, sl2, h1, heq⟩

/-- **3-Call `H_MSG` Collision Decomposition (varying `(shape4, root)` under a shared oracle):** -/
theorem hMsg_multiKey_collision {R28 RSlot S4 Root KMsg Dig XOut : Type}
    [DecidableEq R28] [DecidableEq RSlot] [DecidableEq S4] [DecidableEq Root]
    [DecidableEq KMsg] [DecidableEq Dig]
    (O : HMsgOracles R28 RSlot S4 Root KMsg Dig XOut)
    (r1 r2 : R28) (sl1 sl2 : RSlot) (s4_1 s4_2 : S4) (rt1 rt2 : Root)
    (ctx1 msg1 ctx2 msg2 : List UInt8)
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (hne : (r1, sl1, s4_1, rt1, ctx1, msg1) ≠ (r2, sl2, s4_2, rt2, ctx2, msg2))
    (heq : hMsgEval O r1 sl1 s4_1 rt1 ctx1 msg1 = hMsgEval O r2 sl2 s4_2 rt2 ctx2 msg2) :
    HMsgCollision O := by
  let km1 := O.h0xC r1 s4_1 rt1
  let km2 := O.h0xC r2 s4_2 rt2
  let d1  := O.hRaw km1 (ctxFrame ctx1 msg1)
  let d2  := O.hRaw km2 (ctxFrame ctx2 msg2)
  by_cases h1 : (d1, r1, sl1) = (d2, r2, sl2)
  · have hd  : d1 = d2   := congrArg (fun t => t.1) h1
    have hr  : r1 = r2   := congrArg (fun t => t.2.1) h1
    have hsl : sl1 = sl2 := congrArg (fun t => t.2.2) h1
    by_cases hkc : (r1, s4_1, rt1) = (r2, s4_2, rt2)
    · have hs4 : s4_1 = s4_2 := congrArg (fun t => t.2.1) hkc
      have hrt : rt1 = rt2   := congrArg (fun t => t.2.2) hkc
      have hkm : km1 = km2   := by dsimp only [km1, km2]; rw [hr, hs4, hrt]
      have hcf_ne : ctxFrame ctx1 msg1 ≠ ctxFrame ctx2 msg2 := by
        intro hcf
        have ⟨hc, hm⟩ := ctxFrame_injective hc1 hc2 hcf
        apply hne; rw [hr, hsl, hs4, hrt, hc, hm]
      exact HMsgCollision.colRawSameKey km1 _ _ hcf_ne (by dsimp only [d1, d2] at hd; rwa [← hkm] at hd)
    · by_cases hkm : km1 = km2
      · exact HMsgCollision.col0xC r1 r2 s4_1 s4_2 rt1 rt2 hkc hkm
      · exact HMsgCollision.colRawCrossKey km1 km2 _ _ hkm hd
  · exact HMsgCollision.col0x1 d1 d2 r1 r2 sl1 sl2 h1 heq

/-- Zero-leakage uniformity of `R[28:32) = r_0 ⊕ ctr`: XOR with any fixed `ctr` is a bijection on `BitVec 32`. -/
theorem r0_xor_ctr_bijective (ctr : BitVec 32) :
    (∀ r1 r2 : BitVec 32, r1 ^^^ ctr = r2 ^^^ ctr → r1 = r2) ∧
    (∀ target : BitVec 32, ∃ r0 : BitVec 32, r0 ^^^ ctr = target) := by
  constructor
  · intro r1 r2 h
    have := congrArg (· ^^^ ctr) h
    simp [BitVec.xor_assoc] at this
    exact this
  · intro target
    refine ⟨target ^^^ ctr, ?_⟩
    simp [BitVec.xor_assoc]

/-! ### Part 4: Appendix C `AuditKey` (`0xE:2`/`0xE:3`) Packing, XOR Round-Trip & 6-Branch Classification -/

def packAuditMeta (dev cnt : Nat) : Option (BitVec 64) :=
  if 1 ≤ dev ∧ dev < 2 ^ 24 ∧ cnt < 2 ^ 40 - 1 then
    some (BitVec.ofNat 64 (dev * 2 ^ 40 + cnt))
  else none

def unpackAuditMeta (m : BitVec 64) : Nat × Nat :=
  (m.toNat / 2 ^ 40, m.toNat % 2 ^ 40)

theorem auditMeta_roundtrip {dev cnt : Nat} (hd1 : 1 ≤ dev) (hd2 : dev < 2 ^ 24) (hc : cnt < 2 ^ 40 - 1) :
    ∃ m : BitVec 64, packAuditMeta dev cnt = some m ∧ unpackAuditMeta m = (dev, cnt) := by
  refine ⟨BitVec.ofNat 64 (dev * 2 ^ 40 + cnt), ?_, ?_⟩
  · unfold packAuditMeta
    have hcond : 1 ≤ dev ∧ dev < 2 ^ 24 ∧ cnt < 2 ^ 40 - 1 := ⟨hd1, hd2, hc⟩
    simp [hcond]
  · unfold unpackAuditMeta
    simp only [BitVec.toNat_ofNat]
    have hlt : dev * 2 ^ 40 + cnt < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    refine Prod.ext ?_ ?_ <;> omega

theorem auditMeta_rejects_sentinel :
    (∀ cnt, packAuditMeta 0 cnt = none) ∧
    (∀ dev, packAuditMeta dev (2 ^ 40 - 1) = none) := by
  constructor
  · intro cnt; unfold packAuditMeta; simp
  · intro dev; unfold packAuditMeta; simp

/-- 64-bit XOR one-time mask encryption/decryption (`R[20:28) = meta8 ⊕ AK_MASK[0:8)`). -/
theorem audit_xor_roundtrip (meta8 mask8 : BitVec 64) :
    (meta8 ^^^ mask8) ^^^ mask8 = meta8 := by
  simp [BitVec.xor_assoc]

inductive AuditClass where
  | invalidDevice | firstObserved | otherDevice | localRollback | monotonicNext | unobservedGap
  deriving DecidableEq, Repr

def classifyAudit (prev : Option (Nat × Nat)) (curDev curCnt : Nat) : AuditClass :=
  if curDev = 0 then .invalidDevice
  else match prev with
    | none => .firstObserved
    | some (pDev, pCnt) =>
      if curDev ≠ pDev then .otherDevice
      else if curCnt ≤ pCnt then .localRollback
      else if curCnt = pCnt + 1 then .monotonicNext
      else .unobservedGap

/-- Exact 6-branch characterization & precedence of Appendix C `classifyAudit`. -/
theorem classifyAudit_branches (prev : Option (Nat × Nat)) (curDev curCnt : Nat) :
    (curDev = 0 → classifyAudit prev curDev curCnt = .invalidDevice) ∧
    (curDev ≠ 0 → prev = none → classifyAudit prev curDev curCnt = .firstObserved) ∧
    (∀ pDev pCnt, curDev ≠ 0 → prev = some (pDev, pCnt) → curDev ≠ pDev →
      classifyAudit prev curDev curCnt = .otherDevice) ∧
    (∀ pCnt, curDev ≠ 0 → prev = some (curDev, pCnt) → curCnt ≤ pCnt →
      classifyAudit prev curDev curCnt = .localRollback) ∧
    (∀ pCnt, curDev ≠ 0 → prev = some (curDev, pCnt) → curCnt = pCnt + 1 →
      classifyAudit prev curDev curCnt = .monotonicNext) ∧
    (∀ pCnt, curDev ≠ 0 → prev = some (curDev, pCnt) → curCnt > pCnt + 1 →
      classifyAudit prev curDev curCnt = .unobservedGap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; simp [classifyAudit, h0]
  · intro hne hp; simp [classifyAudit, hne, hp]
  · intro pDev pCnt hne hp hdev; simp [classifyAudit, hne, hp, hdev]
  · intro pCnt hne hp hle; simp [classifyAudit, hne, hp, hle]
  · intro pCnt hne hp heq
    simp [classifyAudit, hne, hp, heq]
  · intro pCnt hne hp hgt
    have hnotle : ¬ (curCnt ≤ pCnt) := by omega
    have hnoteq : curCnt ≠ pCnt + 1 := by omega
    simp [classifyAudit, hne, hp, hnotle, hnoteq]

end Blincs20261223.WireAndHMsg

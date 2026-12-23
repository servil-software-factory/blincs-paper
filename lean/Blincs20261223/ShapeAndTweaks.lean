/-!
Blincs20261223.ShapeAndTweaks — Formal Verification of BLINCS `shape4` & 58-Bit Tweaks (rev 2026-12-23)

Proves (Mathlib-free, Lean 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only):
  1. Exact 26-bit `shape4` encoding (`1 ≤ d ≤ 4`, `8 ≤ H ≤ 40`, active `h_l ∈ [1, 40]`, inactive `0`,
     reserved `bits[31:26] = 0`): `packShape4` / `unpackShape4` round-trip, injectivity, and exact
     validation of all 6 Table 13 shapes plus rejection of all 6 normative `blincs_kat.json` reject shapes.
  2. All 9 constant-shift `< 2^58` counter-tweak constructors (`tWotsChain`, `tWotsPrf`, `tWotsFold`,
     `tForsFold`, `tHtNode`, `tKdf`, `tForsPrf`, `tForsLeaf`, `tForsNode`) with exact `BLINCS_SPEC.tex`
     §2 bit layouts (using non-overlapping arithmetic sums on disjoint bit fields).
  3. Range & CLI-seek safety: every valid tweak satisfies `2^54 ≤ t < 2^58` (disjoint from all raw-mode
     BLAKE3 chunk counters `c < 2^54`, i.e., 16 EiB) and `64 * t + 31 < 2^64` (`b3sum --keyed --seek`).
  4. Global pairwise disjointness across all 9 families (`36` pairs) AND exact field-by-field injectivity
     within each family for all valid `shape4` up to `H = 40, d = 4` (including `tHtNode` binary-heap
     decoding of `(h, u)` at fixed `h_l` and pure 4-ary `tForsNode` `h ∈ 1..4, u < 64`).
  5. All 18 structured Table 9 `blincs_kat.json` domain-separation KAT tweaks proved by kernel `decide`.
-/

namespace Blincs20261223.ShapeAndTweaks

/-! ### Part 1: 26-Bit `shape4` Encoding, Validation & Table 13 / Reject Shapes -/

/-- Wire representation of `shape4` as a 4-tuple of layer heights plus layer count `d`. -/
structure VKShape where
  d  : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  deriving DecidableEq, Repr

def VKShape.heightAt (s : VKShape) : Nat → Nat
  | 0 => s.h0
  | 1 => s.h1
  | 2 => s.h2
  | 3 => s.h3
  | _ => 0

def VKShape.totalH (s : VKShape) : Nat :=
  s.h0 + s.h1 + s.h2 + s.h3

/-- Normative `shape4` validity predicate (`BLINCS_SPEC.tex` §2 & Appendix A). -/
def VKShape.Valid (s : VKShape) : Prop :=
  1 ≤ s.d ∧ s.d ≤ 4 ∧
  8 ≤ s.totalH ∧ s.totalH ≤ 40 ∧
  (∀ l, l < 4 → if l < s.d then 1 ≤ s.heightAt l ∧ s.heightAt l ≤ 40 else s.heightAt l = 0)

def VKShape.validBool (s : VKShape) : Bool :=
  (1 ≤ s.d) && (s.d ≤ 4) &&
  (8 ≤ s.totalH) && (s.totalH ≤ 40) &&
  ([0, 1, 2, 3].all fun l =>
    if l < s.d then (1 ≤ s.heightAt l) && (s.heightAt l ≤ 40) else s.heightAt l == 0)

theorem VKShape.validBool_iff (s : VKShape) : s.validBool = true ↔ s.Valid := by
  unfold validBool Valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true]
  constructor
  · rintro ⟨⟨⟨⟨hd1, hd4⟩, hH8⟩, hH40⟩, ⟨c0, ⟨c1, ⟨c2, c3⟩⟩⟩⟩
    refine ⟨hd1, hd4, hH8, hH40, fun l hl => ?_⟩
    match l, hl with
    | 0, _ => split at c0 <;> simp_all
    | 1, _ => split at c1 <;> simp_all
    | 2, _ => split at c2 <;> simp_all
    | 3, _ => split at c3 <;> simp_all
  · rintro ⟨hd1, hd4, hH8, hH40, hall⟩
    refine ⟨⟨⟨⟨hd1, hd4⟩, hH8⟩, hH40⟩, ?_, ?_, ?_, ?_⟩
    · have h := hall 0 (by omega); split <;> simp_all
    · have h := hall 1 (by omega); split <;> simp_all
    · have h := hall 2 (by omega); split <;> simp_all
    · have h := hall 3 (by omega); split <;> simp_all

/-- Pack `VKShape` into little-endian `u32` (26 low bits used; `bits[31:26] = 0`). -/
def packShape4 (s : VKShape) : Nat :=
  (s.d - 1) + s.h0 * 4 + s.h1 * 256 + s.h2 * 16384 + s.h3 * 1048576

/-- Unpack little-endian `u32` into `Option VKShape` (rejects nonzero `bits[31:26]` and invalid shapes). -/
def unpackShape4 (v : Nat) : Option VKShape :=
  if v ≥ 2 ^ 26 then none
  else
    let d  := (v % 4) + 1
    let h0 := (v / 4) % 64
    let h1 := (v / 256) % 64
    let h2 := (v / 16384) % 64
    let h3 := (v / 1048576) % 64
    let sh : VKShape := ⟨d, h0, h1, h2, h3⟩
    if sh.validBool then some sh else none

/-- Little-endian 4-byte hex helper matching `shape4` byte strings (e.g. `268a0300` -> `0x00038a26`). -/
def u32FromLEBytes (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

theorem packShape4_lt_2p26 (s : VKShape) (hv : s.Valid) : packShape4 s < 2 ^ 26 := by
  rcases hv with ⟨hd1, hd4, _, _, hall⟩
  have h0 : s.h0 ≤ 40 := by
    have := hall 0 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  have h1 : s.h1 ≤ 40 := by
    have := hall 1 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  have h2 : s.h2 ≤ 40 := by
    have := hall 2 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  have h3 : s.h3 ≤ 40 := by
    have := hall 3 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  unfold packShape4; omega

theorem unpack_packShape4 (s : VKShape) (hv : s.Valid) :
    unpackShape4 (packShape4 s) = some s := by
  have hlt := packShape4_lt_2p26 s hv
  have hvb : s.validBool = true := (VKShape.validBool_iff s).mpr hv
  rcases hv with ⟨hd1, hd4, _, _, hall⟩
  have h0 : s.h0 < 64 := by
    have := hall 0 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  have h1 : s.h1 < 64 := by
    have := hall 1 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  have h2 : s.h2 < 64 := by
    have := hall 2 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  have h3 : s.h3 < 64 := by
    have := hall 3 (by omega); split at this <;> simp [VKShape.heightAt] at this <;> omega
  unfold unpackShape4
  have hnotge : ¬ (packShape4 s ≥ 2 ^ 26) := by omega
  simp only [hnotge, ite_false]
  have heq : VKShape.mk (packShape4 s % 4 + 1) (packShape4 s / 4 % 64)
      (packShape4 s / 256 % 64) (packShape4 s / 16384 % 64) (packShape4 s / 1048576 % 64) = s := by
    cases s with | mk d hh0 hh1 hh2 hh3 =>
    dsimp only at hd1 hd4 h0 h1 h2 h3
    unfold packShape4; simp only [VKShape.mk.injEq]; omega
  rw [heq, hvb]; rfl

theorem pack_unpackShape4 (v : Nat) (s : VKShape) (hu : unpackShape4 v = some s) :
    packShape4 s = v ∧ s.Valid := by
  unfold unpackShape4 at hu
  by_cases hge : v ≥ 2 ^ 26
  · simp [hge] at hu
  · simp only [hge, ite_false] at hu
    by_cases hvb : (VKShape.mk (v % 4 + 1) (v / 4 % 64) (v / 256 % 64) (v / 16384 % 64) (v / 1048576 % 64)).validBool = true
    · simp only [hvb, ite_true, Option.some.injEq] at hu
      subst hu
      refine ⟨?_, (VKShape.validBool_iff _).mp hvb⟩
      unfold packShape4; dsimp only; omega
    · simp [hvb] at hu

theorem packShape4_injective (s1 s2 : VKShape) (hv1 : s1.Valid) (hv2 : s2.Valid)
    (heq : packShape4 s1 = packShape4 s2) : s1 = s2 := by
  have h1 := unpack_packShape4 s1 hv1
  have h2 := unpack_packShape4 s2 hv2
  rw [heq] at h1
  rw [h1] at h2
  injection h2

/-- Exact `4q` (`k=16, a=8`) signature byte length `32 + 3328 + 16 * (64*d + H)` (locked Dec 23, 2026). -/
def sigBytes4q (s : VKShape) : Nat :=
  32 + 3328 + 16 * (64 * s.d + s.totalH)

/-- Locked Dec 23, 2026 `H = 33` geometries (`Epoch-Pinned [19, 14]` and `Core [9, 10, 14]`). -/
def shapeEpoch33 : VKShape := ⟨2, 19, 14,  0, 0⟩   -- 4d0e0000  [19, 14]
def shapeCore33  : VKShape := ⟨3,  9, 10, 14, 0⟩   -- 268a0300  [9, 10, 14]

theorem locked_h33_shapes_and_4q_sizes :
    packShape4 shapeEpoch33 = u32FromLEBytes 0x4d 0x0e 0x00 0x00 ∧
    sigBytes4q shapeEpoch33 = 5936 ∧
    packShape4 shapeCore33  = u32FromLEBytes 0x26 0x8a 0x03 0x00 ∧
    sigBytes4q shapeCore33  = 6960 ∧
    shapeEpoch33.validBool = true ∧
    shapeCore33.validBool  = true := by
  decide

/-- All 6 Table 13 profiles (Core default + Appendix A / B profiles, rev 2026-12-23). -/
def shapeEphem8  : VKShape := ⟨1,  8,  0,  0, 0⟩   -- 20000000  [8]
def shapeSmall14 : VKShape := ⟨1, 14,  0,  0, 0⟩   -- 38000000  [14]
def shapeFleet21 : VKShape := ⟨2,  7, 14,  0, 0⟩   -- 1d0e0000  [7, 14]
def shapeLarge40 : VKShape := ⟨4,  8,  8, 10, 14⟩  -- 2388e200  [8, 8, 10, 14]

theorem table13_pack_and_sizes :
    packShape4 shapeEphem8  = u32FromLEBytes 0x20 0x00 0x00 0x00 ∧ sigBytes4q shapeEphem8  = 4512 ∧
    packShape4 shapeSmall14 = u32FromLEBytes 0x38 0x00 0x00 0x00 ∧ sigBytes4q shapeSmall14 = 4608 ∧
    packShape4 shapeFleet21 = u32FromLEBytes 0x1d 0x0e 0x00 0x00 ∧ sigBytes4q shapeFleet21 = 5744 ∧
    packShape4 shapeCore33  = u32FromLEBytes 0x26 0x8a 0x03 0x00 ∧ sigBytes4q shapeCore33  = 6960 ∧
    packShape4 shapeEpoch33 = u32FromLEBytes 0x4d 0x0e 0x00 0x00 ∧ sigBytes4q shapeEpoch33 = 5936 ∧
    packShape4 shapeLarge40 = u32FromLEBytes 0x23 0x88 0xe2 0x00 ∧ sigBytes4q shapeLarge40 = 8096 := by
  decide

theorem table13_all_valid :
    shapeEphem8.Valid ∧ shapeSmall14.Valid ∧ shapeFleet21.Valid ∧
    shapeCore33.Valid ∧ shapeEpoch33.Valid ∧ shapeLarge40.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (VKShape.validBool_iff _).mp rfl

/-- All 6 normative reject shapes from `blincs_kat.json` (`reject_shapes`) are rejected by `unpackShape4`. -/
theorem kat_reject_shapes_all_none :
    unpackShape4 (u32FromLEBytes 0x26 0x8a 0x03 0x04) = none ∧ -- reserved bits [31:26] nonzero on Core [9,10,14]
    unpackShape4 (u32FromLEBytes 0x1c 0x00 0x00 0x00) = none ∧ -- H = 7 < 8
    unpackShape4 (u32FromLEBytes 0x51 0x15 0x00 0x00) = none ∧ -- H = 41 > 40 ([20,21])
    unpackShape4 (u32FromLEBytes 0x01 0x08 0x00 0x00) = none ∧ -- h_0 = 0 for active layer
    unpackShape4 (u32FromLEBytes 0xa4 0x00 0x00 0x00) = none ∧ -- h_0 = 41 > 40
    unpackShape4 (u32FromLEBytes 0x20 0x08 0x00 0x00) = none := by -- unused h_1 = 8 nonzero
  decide

/-! ### Part 2: All 9 Constant-Shift `< 2^58` Counter Tweaks & Global Disjointness / Injectivity -/

/-- Family 0 (`top2 = 0, sub = 0`): `WOTS_CHAIN` — `(1<<54) | (0<<51) | (l<<49) | (pos<<9) | (c<<2) | step`. -/
def tWotsChain (l pos c step : Nat) : Nat :=
  1 * 2 ^ 54 + 0 * 2 ^ 51 + l * 2 ^ 49 + pos * 2 ^ 9 + c * 2 ^ 2 + step

/-- Family 1 (`top2 = 0, sub = 1`): `WOTS_PRF` — `(1<<54) | (1<<51) | (l<<49) | (pos<<7) | pair`. -/
def tWotsPrf (l pos pair : Nat) : Nat :=
  1 * 2 ^ 54 + 1 * 2 ^ 51 + l * 2 ^ 49 + pos * 2 ^ 7 + pair

/-- Family 2 (`top2 = 0, sub = 2`): `WOTS_FOLD` — `(1<<54) | (2<<51) | (l<<49) | (pos<<6) | st`. -/
def tWotsFold (l pos st : Nat) : Nat :=
  1 * 2 ^ 54 + 2 * 2 ^ 51 + l * 2 ^ 49 + pos * 2 ^ 6 + st

/-- Family 3 (`top2 = 0, sub = 3`): `FORS_FOLD` — `(1<<54) | (3<<51) | (J<<4) | st`. -/
def tForsFold (J st : Nat) : Nat :=
  1 * 2 ^ 54 + 3 * 2 ^ 51 + J * 2 ^ 4 + st

/-- Family 4 (`top2 = 0, sub = 4`): `HT_NODE` — `(1<<54) | (4<<51) | (l<<40) | ((tree<<hl) + (2^(hl-h) + u))`. -/
def tHtNode (l tree hl h u : Nat) : Nat :=
  1 * 2 ^ 54 + 4 * 2 ^ 51 + l * 2 ^ 40 + (tree * 2 ^ hl + (2 ^ (hl - h) + u))

/-- Family 5 (`top2 = 0, sub = 5`): `KDF` (`0x1, 0x2, 0x3, 0xC, 0xE`) — `(1<<54) | (5<<51) | (dom<<47) | tag`. -/
def tKdf (dom tag : Nat) : Nat :=
  1 * 2 ^ 54 + 5 * 2 ^ 51 + dom * 2 ^ 47 + tag

/-- Family 6 (`top2 = 1`): `FORS_PRF` — `(1<<56) | (J<<15) | (i<<11) | pair`. -/
def tForsPrf (J i pair : Nat) : Nat :=
  1 * 2 ^ 56 + J * 2 ^ 15 + i * 2 ^ 11 + pair

/-- Family 7 (`top2 = 2`): `FORS_LEAF` — `(2<<56) | (J<<15) | (i<<11) | g`. -/
def tForsLeaf (J i g : Nat) : Nat :=
  2 * 2 ^ 56 + J * 2 ^ 15 + i * 2 ^ 11 + g

/-- Family 8 (`top2 = 3`): `FORS_NODE` — `(3<<56) | (J<<16) | (i<<12) | (h<<9) | u`. -/
def tForsNode (J i h u : Nat) : Nat :=
  3 * 2 ^ 56 + J * 2 ^ 16 + i * 2 ^ 12 + h * 2 ^ 9 + u

/-- Canonical 9-way structured domain tag for global pairwise disjointness. -/
inductive TweakFamily where
  | wotsChain | wotsPrf | wotsFold | forsFold | htNode | kdf
  | forsPrf | forsLeaf | forsNode
  deriving DecidableEq, Repr

/-- Safe packing-superset call descriptor (supports all valid `shape4` up to `H ≤ 40, d ≤ 4`;
    bounds such as `st < 64` or `h ≤ 7` strictly contain Table 2's normative ranges, strengthening
    the range and disjointness theorems without permitting reserved Table 2 encodings). -/
inductive ValidTweakCall where
  | wotsChain (l pos c step : Nat)
      (hl : l < 4) (hpos : pos < 2 ^ 40) (hc : c < 64) (hstep : step < 4)
  | wotsPrf (l pos pair : Nat)
      (hl : l < 4) (hpos : pos < 2 ^ 40) (hpair : pair < 32)
  | wotsFold (l pos st : Nat)
      (hl : l < 4) (hpos : pos < 2 ^ 40) (hst : st < 64)
  | forsFold (J st : Nat)
      (hJ : J < 2 ^ 40) (hst : st < 5)
  | htNode (l tree hl h u : Nat)
      (hl4 : l < 4) (hhl1 : 1 ≤ hl) (hhl40 : hl ≤ 40)
      (hpos : tree * 2 ^ hl < 2 ^ 40) (hh1 : 1 ≤ h) (hhh : h ≤ hl) (hu : u < 2 ^ (hl - h))
  | kdf (dom tag : Nat)
      (hdom : dom < 16) (htag : tag < 2 ^ 47)
  | forsPrf (J i pair : Nat)
      (hJ : J < 2 ^ 40) (hi : i < 16) (hpair : pair < 1024)
  | forsLeaf (J i g : Nat)
      (hJ : J < 2 ^ 40) (hi : i < 16) (hg : g < 2048)
  | forsNode (J i h u : Nat)
      (hJ : J < 2 ^ 40) (hi : i < 16) (hh1 : 1 ≤ h) (hh7 : h ≤ 7) (hu : u < 512)

def ValidTweakCall.family : ValidTweakCall → TweakFamily
  | .wotsChain .. => .wotsChain
  | .wotsPrf   .. => .wotsPrf
  | .wotsFold  .. => .wotsFold
  | .forsFold  .. => .forsFold
  | .htNode    .. => .htNode
  | .kdf       .. => .kdf
  | .forsPrf   .. => .forsPrf
  | .forsLeaf  .. => .forsLeaf
  | .forsNode  .. => .forsNode

def ValidTweakCall.val : ValidTweakCall → Nat
  | .wotsChain l pos c step .. => tWotsChain l pos c step
  | .wotsPrf   l pos pair ..   => tWotsPrf l pos pair
  | .wotsFold  l pos st ..     => tWotsFold l pos st
  | .forsFold  J st ..         => tForsFold J st
  | .htNode    l tree hl h u .. => tHtNode l tree hl h u
  | .kdf       dom tag ..      => tKdf dom tag
  | .forsPrf   J i pair ..     => tForsPrf J i pair
  | .forsLeaf  J i g ..        => tForsLeaf J i g
  | .forsNode  J i h u ..      => tForsNode J i h u

private theorem ht_payload_lt {tree hl h u : Nat}
    (hhl40 : hl ≤ 40) (hpos : tree * 2 ^ hl < 2 ^ 40) (hh1 : 1 ≤ h) (hhh : h ≤ hl) (hu : u < 2 ^ (hl - h)) :
    tree * 2 ^ hl + (2 ^ (hl - h) + u) < 2 ^ 40 := by
  have hpow : 2 ^ (hl - h) + 2 ^ (hl - h) ≤ 2 ^ hl := by
    have hlt : hl - h + 1 ≤ hl := by omega
    calc 2 ^ (hl - h) + 2 ^ (hl - h)
        = 2 ^ (hl - h + 1) := by rw [Nat.pow_succ]; omega
      _ ≤ 2 ^ hl := Nat.pow_le_pow_right (by omega) hlt
  have hslot : 2 ^ (hl - h) + u < 2 ^ hl := by omega
  have hdvd : 2 ^ hl ∣ 2 ^ 40 := Nat.pow_dvd_pow 2 hhl40
  rcases hdvd with ⟨q, hq⟩
  have htree : tree < q := by
    cases Nat.lt_or_ge tree q with
    | inl hlt => exact hlt
    | inr hge =>
      have h1 : q * 2 ^ hl ≤ tree * 2 ^ hl := Nat.mul_le_mul_right _ hge
      rw [Nat.mul_comm] at hq
      omega
  have hstep : (tree + 1) * 2 ^ hl ≤ q * 2 ^ hl := Nat.mul_le_mul_right _ htree
  rw [Nat.add_mul, Nat.one_mul] at hstep
  rw [Nat.mul_comm] at hq
  omega

/-- Every valid structured tweak lies strictly in `[2^54, 2^58)`, hence:
    (a) disjoint from all raw-mode BLAKE3 chunk counters `c < 2^54` (16 EiB), and
    (b) `64 * t + 31 < 2^64` (`b3sum --keyed --seek` safe). -/
theorem validTweak_bounds (call : ValidTweakCall) :
    2 ^ 54 ≤ call.val ∧ call.val < 2 ^ 58 ∧ 64 * call.val + 31 < 2 ^ 64 := by
  cases call with
  | wotsChain l pos c step hl hpos hc hstep =>
    dsimp only [ValidTweakCall.val, tWotsChain]; omega
  | wotsPrf l pos pair hl hpos hpair =>
    dsimp only [ValidTweakCall.val, tWotsPrf]; omega
  | wotsFold l pos st hl hpos hst =>
    dsimp only [ValidTweakCall.val, tWotsFold]; omega
  | forsFold J st hJ hst =>
    dsimp only [ValidTweakCall.val, tForsFold]; omega
  | htNode l tree hl h u hl4 hhl1 hhl40 hpos hh1 hhh hu =>
    have hp := ht_payload_lt hhl40 hpos hh1 hhh hu
    dsimp only [ValidTweakCall.val, tHtNode]; omega
  | kdf dom tag hdom htag =>
    dsimp only [ValidTweakCall.val, tKdf]; omega
  | forsPrf J i pair hJ hi hpair =>
    dsimp only [ValidTweakCall.val, tForsPrf]; omega
  | forsLeaf J i g hJ hi hg =>
    dsimp only [ValidTweakCall.val, tForsLeaf]; omega
  | forsNode J i h u hJ hi hh1 hh7 hu =>
    dsimp only [ValidTweakCall.val, tForsNode]; omega

/-- Raw-mode BLAKE3 chunk counters (`c < 2^54`) NEVER collide with any structured tweak. -/
theorem rawChunk_disjoint_from_structured (c : Nat) (hc : c < 2 ^ 54) (call : ValidTweakCall) :
    c ≠ call.val := by
  have h := (validTweak_bounds call).1
  omega

/-- Exact range-partition decoder mapping any valid tweak value back to its unique `TweakFamily`. -/
def decodeFamily (t : Nat) : Option TweakFamily :=
  if t < 2 ^ 54 then none
  else if t < 2 ^ 54 + 1 * 2 ^ 51 then some .wotsChain
  else if t < 2 ^ 54 + 2 * 2 ^ 51 then some .wotsPrf
  else if t < 2 ^ 54 + 3 * 2 ^ 51 then some .wotsFold
  else if t < 2 ^ 54 + 4 * 2 ^ 51 then some .forsFold
  else if t < 2 ^ 54 + 5 * 2 ^ 51 then some .htNode
  else if t < 2 ^ 54 + 6 * 2 ^ 51 then some .kdf
  else if t < 1 * 2 ^ 56 then none
  else if t < 2 * 2 ^ 56 then some .forsPrf
  else if t < 3 * 2 ^ 56 then some .forsLeaf
  else if t < 4 * 2 ^ 56 then some .forsNode
  else none

private theorem ite_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · exact absurd ‹p› h
  · rfl

private theorem ite_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹¬ p›

theorem decodeFamily_val (call : ValidTweakCall) : decodeFamily call.val = some call.family := by
  cases call with
  | wotsChain l pos c step hl hpos hc hstep =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tWotsChain]
    rw [ite_f (by omega), ite_t (by omega)]
  | wotsPrf l pos pair hl hpos hpair =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tWotsPrf]
    rw [ite_f (by omega), ite_f (by omega), ite_t (by omega)]
  | wotsFold l pos st hl hpos hst =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tWotsFold]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega)]
  | forsFold J st hJ hst =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tForsFold]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega)]
  | htNode l tree hl h u hl4 hhl1 hhl40 hpos hh1 hhh hu =>
    have hp := ht_payload_lt hhl40 hpos hh1 hhh hu
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tHtNode]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
        ite_t (by omega)]
  | kdf dom tag hdom htag =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tKdf]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
        ite_f (by omega), ite_t (by omega)]
  | forsPrf J i pair hJ hi hpair =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tForsPrf]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
        ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega)]
  | forsLeaf J i g hJ hi hg =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tForsLeaf]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
        ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega)]
  | forsNode J i h u hJ hi hh1 hh7 hu =>
    dsimp only [ValidTweakCall.val, ValidTweakCall.family, decodeFamily, tForsNode]
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
        ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
        ite_t (by omega)]

/-- Global pairwise disjointness across ALL 9 structured families (all 36 unordered pairs). -/
theorem tweaks_pairwise_disjoint (c1 c2 : ValidTweakCall) (heq : c1.val = c2.val) :
    c1.family = c2.family := by
  have h1 := decodeFamily_val c1
  have h2 := decodeFamily_val c2
  rw [heq, h2] at h1
  exact Option.some.inj h1 |>.symm

/-! ### Part 3: Within-Family Field-by-Field Injectivity & All 18 Table 9 KAT Tweaks -/

theorem tWotsChain_injective {l1 pos1 c1 s1 l2 pos2 c2 s2 : Nat}
    (hp1 : pos1 < 2 ^ 40) (hc1 : c1 < 64) (hs1 : s1 < 4)
    (hp2 : pos2 < 2 ^ 40) (hc2 : c2 < 64) (hs2 : s2 < 4)
    (h : tWotsChain l1 pos1 c1 s1 = tWotsChain l2 pos2 c2 s2) :
    l1 = l2 ∧ pos1 = pos2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold tWotsChain at h; omega

theorem tWotsPrf_injective {l1 pos1 p1 l2 pos2 p2 : Nat}
    (hp1 : pos1 < 2 ^ 40) (hr1 : p1 < 32)
    (hp2 : pos2 < 2 ^ 40) (hr2 : p2 < 32)
    (h : tWotsPrf l1 pos1 p1 = tWotsPrf l2 pos2 p2) :
    l1 = l2 ∧ pos1 = pos2 ∧ p1 = p2 := by
  unfold tWotsPrf at h; omega

/-- `tWotsFold` is injective across the entire 6-bit `st < 64` space
    (covering full 6-bit `st < 64`, including 21-call `QuadFold64` `WOTS_FOLD` `st < 21`). -/
theorem tWotsFold_injective {l1 pos1 st1 l2 pos2 st2 : Nat}
    (hp1 : pos1 < 2 ^ 40) (hs1 : st1 < 64)
    (hp2 : pos2 < 2 ^ 40) (hs2 : st2 < 64)
    (h : tWotsFold l1 pos1 st1 = tWotsFold l2 pos2 st2) :
    l1 = l2 ∧ pos1 = pos2 ∧ st1 = st2 := by
  unfold tWotsFold at h; omega

theorem tForsFold_injective {J1 st1 J2 st2 : Nat}
    (hs1 : st1 < 5) (hs2 : st2 < 5)
    (h : tForsFold J1 st1 = tForsFold J2 st2) :
    J1 = J2 ∧ st1 = st2 := by
  unfold tForsFold at h; omega

/-- Binary-heap slot `2^k + u` (`u < 2^k`) uniquely determines BOTH `k` and `u`. -/
theorem heap_slot_injective {k1 u1 k2 u2 : Nat}
    (hu1 : u1 < 2 ^ k1) (hu2 : u2 < 2 ^ k2)
    (h : 2 ^ k1 + u1 = 2 ^ k2 + u2) : k1 = k2 ∧ u1 = u2 := by
  have hk : k1 = k2 := by
    cases Nat.lt_trichotomy k1 k2 with
    | inl hlt =>
      have hpow : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by omega) hlt
      rw [Nat.pow_succ] at hpow; omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        have hpow : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by omega) hgt
        rw [Nat.pow_succ] at hpow; omega
  subst hk; exact ⟨rfl, by omega⟩

/-- At fixed key shape (`h_l` fixed by layer `l`), `tHtNode` is injective on `(l, tree, h, u)`. -/
theorem tHtNode_injective {l1 tree1 h1 u1 l2 tree2 h2 u2 : Nat} (hlOf : Nat → Nat)
    (hhl1 : 1 ≤ hlOf l1 ∧ hlOf l1 ≤ 40) (hhl2 : 1 ≤ hlOf l2 ∧ hlOf l2 ≤ 40)
    (hp1 : tree1 * 2 ^ hlOf l1 < 2 ^ 40) (hp2 : tree2 * 2 ^ hlOf l2 < 2 ^ 40)
    (hh1 : 1 ≤ h1 ∧ h1 ≤ hlOf l1) (hh2 : 1 ≤ h2 ∧ h2 ≤ hlOf l2)
    (hu1 : u1 < 2 ^ (hlOf l1 - h1)) (hu2 : u2 < 2 ^ (hlOf l2 - h2))
    (h : tHtNode l1 tree1 (hlOf l1) h1 u1 = tHtNode l2 tree2 (hlOf l2) h2 u2) :
    l1 = l2 ∧ tree1 = tree2 ∧ h1 = h2 ∧ u1 = u2 := by
  have hb1 := ht_payload_lt hhl1.2 hp1 hh1.1 hh1.2 hu1
  have hb2 := ht_payload_lt hhl2.2 hp2 hh2.1 hh2.2 hu2
  unfold tHtNode at h
  have hl_eq : l1 = l2 := by omega
  subst hl_eq
  have hpay : tree1 * 2 ^ hlOf l1 + (2 ^ (hlOf l1 - h1) + u1) =
              tree2 * 2 ^ hlOf l1 + (2 ^ (hlOf l1 - h2) + u2) := by omega
  have hslot1 : 2 ^ (hlOf l1 - h1) + u1 < 2 ^ hlOf l1 := by
    have hpow : 2 ^ (hlOf l1 - h1 + 1) ≤ 2 ^ hlOf l1 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at hpow; omega
  have hslot2 : 2 ^ (hlOf l1 - h2) + u2 < 2 ^ hlOf l1 := by
    have hpow : 2 ^ (hlOf l1 - h2 + 1) ≤ 2 ^ hlOf l1 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at hpow; omega
  have htree : tree1 = tree2 := by
    have hdiv := congrArg (· / 2 ^ hlOf l1) hpay
    have hpos : 0 < 2 ^ hlOf l1 := Nat.two_pow_pos (hlOf l1)
    rw [Nat.mul_comm tree1 _, Nat.mul_comm tree2 _,
        Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hslot1, Nat.div_eq_of_lt hslot2] at hdiv
    omega
  subst htree
  have hslot_eq : 2 ^ (hlOf l1 - h1) + u1 = 2 ^ (hlOf l1 - h2) + u2 := by omega
  rcases heap_slot_injective hu1 hu2 hslot_eq with ⟨hk, hu⟩
  exact ⟨rfl, rfl, by omega, hu⟩

theorem tKdf_injective {d1 tag1 d2 tag2 : Nat}
    (ht1 : tag1 < 2 ^ 47) (ht2 : tag2 < 2 ^ 47)
    (h : tKdf d1 tag1 = tKdf d2 tag2) :
    d1 = d2 ∧ tag1 = tag2 := by
  unfold tKdf at h; omega

theorem tForsPrf_injective {J1 i1 p1 J2 i2 p2 : Nat}
    (hi1 : i1 < 16) (hp1 : p1 < 1024)
    (hi2 : i2 < 16) (hp2 : p2 < 1024)
    (h : tForsPrf J1 i1 p1 = tForsPrf J2 i2 p2) :
    J1 = J2 ∧ i1 = i2 ∧ p1 = p2 := by
  unfold tForsPrf at h; omega

theorem tForsLeaf_injective {J1 i1 g1 J2 i2 g2 : Nat}
    (hi1 : i1 < 16) (hg1 : g1 < 2048)
    (hi2 : i2 < 16) (hg2 : g2 < 2048)
    (h : tForsLeaf J1 i1 g1 = tForsLeaf J2 i2 g2) :
    J1 = J2 ∧ i1 = i2 ∧ g1 = g2 := by
  unfold tForsLeaf at h; omega

/-- `tForsNode` is injective on `(J, i, h, u)` across `h ∈ 1..7, u < 512`
    (covering pure 4-ary `h ∈ 1..4, u < 64`). -/
theorem tForsNode_injective {J1 i1 h1 u1 J2 i2 h2 u2 : Nat}
    (hi1 : i1 < 16) (hh1 : 1 ≤ h1 ∧ h1 ≤ 7) (hu1 : u1 < 512)
    (hi2 : i2 < 16) (hh2 : 1 ≤ h2 ∧ h2 ≤ 7) (hu2 : u2 < 512)
    (h : tForsNode J1 i1 h1 u1 = tForsNode J2 i2 h2 u2) :
    J1 = J2 ∧ i1 = i2 ∧ h1 = h2 ∧ u1 = u2 := by
  unfold tForsNode at h; omega

/-- All 18 structured domain KAT tweaks from `blincs_kat.json` (`rev 2026-12-23`, `domain_kats[0..17]`) proved by `decide`. -/
theorem table9_all_18_domain_kats :
    tWotsChain 1 (1000 * 256 + 123) 42 2 = 0x042000007d0f6aa ∧
    tWotsPrf   1 (1000 * 256 + 123) 23   = 0x04a000001f43d97 ∧
    tWotsFold  1 (1000 * 256 + 123) 5    = 0x052000000fa1ec5 ∧
    tWotsFold  1 (1000 * 256 + 123) 20   = 0x052000000fa1ed4 ∧
    tForsFold  0x12345678 2              = 0x058000123456782 ∧
    tHtNode    2 0 14 4 500              = 0x0600200000005f4 ∧
    tKdf 0x1 0 = 0x068800000000000 ∧
    tKdf 0x2 0 = 0x069000000000000 ∧
    tKdf 0x3 0 = 0x069800000000000 ∧
    tKdf 0xC 0 = 0x06e000000000000 ∧
    tKdf 0xE 0 = 0x06f000000000000 ∧
    tKdf 0xE 1 = 0x06f000000000001 ∧
    tKdf 0xE 2 = 0x06f000000000002 ∧
    tKdf 0xE 3 = 0x06f000000000003 ∧
    tKdf 0xE 4 = 0x06f000000000004 ∧
    tForsPrf  0x12345678 5 99   = 0x100091a2b3c2863 ∧
    tForsLeaf 0x12345678 5 200  = 0x200091a2b3c28c8 ∧
    tForsNode 0x12345678 5 2 13 = 0x30012345678540d := by
  decide

end Blincs20261223.ShapeAndTweaks

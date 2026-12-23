import Blincs20261223.Mix64Star
import Blincs20261223.ShapeAndTweaks
import Blincs20261223.WotsFold
import Blincs20261223.Fors4q
import Blincs20261223.WireAndHMsg

/-!
Blincs20261223.Master20261223 — Component Proof Summary & Kernel Refutations for BLINCS (rev 2026-12-23)

Aggregates the standalone component proofs across all 5 modules (without claiming an end-to-end
black-box MU-EUF-CMA reduction, which remains at commit `7532a57` for the v2.5 construction):
  • `Mix64Star`: bijection, `F_2`-linearity, 1-child/2-child zero kernel, fixed-accumulator
    chained `WOTS_FOLD` step zero kernel, 3-wire contrast witnesses, and all 3 KATs;
  • `ShapeAndTweaks`: `shape4` bijection, all 6 Table 13 + 6 reject shapes, 9 `< 2^58` tweaks,
    global pairwise disjointness, within-family injectivity, and all 18 Table 9 KAT tweaks;
  • `WotsFold`: 33-call chained 4-lane `WOTS_FOLD` tweak distinctness & target-linked SM-TCR;
  • `Fors4q`: pure 4-ary FORS (`k=16, a=8`) soundness, target-linked tree/QuadFold16/whole-forest
    SM-TCR extraction, and exact Table 6 / Table 13 / Appendix B closed-form compression counts;
  • `WireAndHMsg`: `ctxFrame`/`meta8` injectivity, byte-indexed `Parse(X)` bounds, `DeriveKeys`/
    `HPRF`/`H_MSG` tweak disjointness and collision dichotomies, `R[28:32)` grinding invariance,
    and Appendix C `AuditKey` round-trip and 6-branch classification.

Also proves 10 direct Lean 4 kernel refutations (`¬ ...`) of broken design alternatives.
-/

namespace Blincs20261223.Master20261223

open Blincs20261223.Mix64Star
open Blincs20261223.ShapeAndTweaks
open Blincs20261223.WotsFold
open Blincs20261223.Fors4q
open Blincs20261223.WireAndHMsg

/-- **Component Summary Theorem (`BLINCS rev 2026-12-23`):**
    Conjunction of core structural invariants across all 5 component modules. -/
theorem blincs_20261223_components_summary :
    -- (1) Mix64* bijection, fixed-acc WOTS_FOLD 0-bit kernel, & 3-wire contrast witness
    ((∀ x y : Block64, mix64Star x = mix64Star y → x = y) ∧ ∀ a : Block64, ∃ b, mix64Star b = a) ∧
    (∀ acc c0 c1 c0' c1',
      ((mix64Star (c0, c1, acc, 0)).1 = (mix64Star (c0', c1', acc, 0)).1 ∧
       (mix64Star (c0, c1, acc, 0)).2.1 = (mix64Star (c0', c1', acc, 0)).2.1 →
       c0 = c0' ∧ c1 = c1') ∧
      ((mix64Star (c0, c1, acc, 0)).2.2.1 = (mix64Star (c0', c1', acc, 0)).2.2.1 ∧
       (mix64Star (c0, c1, acc, 0)).2.2.2 = (mix64Star (c0', c1', acc, 0)).2.2.2 →
       c0 = c0' ∧ c1 = c1')) ∧
    (∃ c0 c1 c2 : Lane, c0 ≠ 0 ∧ (mix64Star (c0, c1, c2, 0)).1 = 0 ∧ (mix64Star (c0, c1, c2, 0)).2.1 = 0) ∧
    -- (2) shape4 round-trip, locked H=33 shapes, general tweak bounds/disjointness, & 3 sample Table 9 tweaks
    --     (full Table 13, 6 reject shapes, and all 18 Table 9 tweaks are proved in ShapeAndTweaks.lean)
    (∀ s, s.Valid → unpackShape4 (packShape4 s) = some s) ∧
    (packShape4 shapeCore33  = u32FromLEBytes 0x26 0x8a 0x03 0x00 ∧ sigBytes4q shapeCore33  = 6960) ∧
    (packShape4 shapeEpoch33 = u32FromLEBytes 0x4d 0x0e 0x00 0x00 ∧ sigBytes4q shapeEpoch33 = 5936) ∧
    (∀ k : ValidTweakCall, 2 ^ 54 ≤ k.val ∧ k.val < 2 ^ 58 ∧ 64 * k.val + 31 < 2 ^ 64) ∧
    (∀ k1 k2 : ValidTweakCall, k1.family ≠ k2.family → k1.val ≠ k2.val) ∧
    (tWotsChain 1 (1000 * 256 + 123) 42 2 = 0x042000007d0f6aa ∧
     tWotsFold  1 (1000 * 256 + 123) 32   = 0x052000000fa1ee0 ∧
     tForsNode  0x12345678 5 2 13         = 0x30012345678540d) ∧
    -- (3) WOTS_FOLD 33 calls & exact closed-form counts
    (wotsFoldCompsPerLayer = 33 ∧ keyGenComps 14 = 5275650 ∧
     verifyShortComps 3 33 = 487 ∧ verifyShortComps 2 33 = 365 ∧ signCorePreC3 0 = 502304) ∧
    -- (4) Wire framing, Parse(X) bounds, all 36 KDF tweak pairs distinct, & AuditKey
    (∀ ctx1 msg1 ctx2 msg2, ctx1.length ≤ 255 → ctx2.length ≤ 255 →
      ctxFrame ctx1 msg1 = ctxFrame ctx2 msg2 → ctx1 = ctx2 ∧ msg1 = msg2) ∧
    (∀ (H : Nat) (X : Digest32), (∀ i : Fin 16, (parseX H X).1 i < 256) ∧ (parseX H X).2 < 2 ^ H) ∧
    (∀ i j : Fin 9, i ≠ j → allKdfTweaks i ≠ allKdfTweaks j) ∧
    (∀ dev cnt, 1 ≤ dev → dev < 2 ^ 24 → cnt < 2 ^ 40 - 1 →
      ∃ m, packAuditMeta dev cnt = some m ∧ unpackAuditMeta m = (dev, cnt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mix64Star_bijective
  · exact mix64Star_wotsFold_step_zero_kernel_fixed_acc
  · exact mix64Star_3wire_col_has_nontrivial_kernel
  · exact fun s hs => unpack_packShape4 s hs
  · exact ⟨locked_h33_shapes_and_4q_sizes.2.2.1, locked_h33_shapes_and_4q_sizes.2.2.2.1⟩
  · exact ⟨locked_h33_shapes_and_4q_sizes.1, locked_h33_shapes_and_4q_sizes.2.1⟩
  · exact fun k => validTweak_bounds k
  · exact fun k1 k2 hf heq => hf (tweaks_pairwise_disjoint k1 k2 heq)
  · exact ⟨table9_all_18_domain_kats.1,
           table9_all_18_domain_kats.2.2.2.1,
           table9_all_18_domain_kats.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨wotsFoldCompsPerLayer_eq_33,
           exact_20261223_compression_counts.2.2.2.2.1,
           exact_20261223_compression_counts.2.2.2.2.2.2.2.1,
           exact_20261223_compression_counts.2.2.2.2.2.2.2.2.2.1,
           exact_20261223_compression_counts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · exact fun c1 m1 c2 m2 hc1 hc2 heq => ctxFrame_injective hc1 hc2 heq
  · exact fun H X => parseX_bounds H X
  · exact deriveKeys_hprf_hmsg_tweaks_pairwise_distinct
  · exact fun dev cnt hd1 hd2 hc => auditMeta_roundtrip hd1 hd2 hc

/-! ### 10 Direct Lean 4 Kernel Refutations (`¬ ...`) of Broken Design Alternatives -/

/-- Refutation 1: Dropping `rolB a2 12` from `Mix64*`'s `a1` equation destroys the 2-child `R0_Col`
    zero-kernel property (`(0x01..01, 0x01..01, 0, 0)` annihilates both `a0` and `a1'`). -/
theorem refute_mix64_drop_a2_rot12_zero_kernel :
    ∃ c0 c1 : Lane, c0 ≠ 0 ∧
      (let a2 := c0 ^^^ rolB c1 4 ^^^ rolB c1 1
       let a3 := rolB c0 8 ^^^ c1
       let a0 := c0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15 ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15
       let a1_drop12 := c1 ^^^ rolB a2 7 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10
       a0 = 0 ∧ a1_drop12 = 0) :=
  ⟨0x01010101010101010101010101010101#128,
   0x01010101010101010101010101010101#128,
   by decide, by decide⟩

/-- Refutation 2: 3-wire 4-ary `FORS_NODE` does NOT have a `0 b` `R0_Col` kernel. -/
theorem refute_3wire_col_zero_kernel :
    ¬ (∀ c0 c1 c2 : Lane,
        (mix64Star (c0, c1, c2, 0)).1 = 0 →
        (mix64Star (c0, c1, c2, 0)).2.1 = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
  intro h
  rcases mix64Star_3wire_col_has_nontrivial_kernel with ⟨c0, c1, c2, hne, h0, h1⟩
  exact hne (h c0 c1 c2 h0 h1).1

/-- Refutation 3: 3-wire 4-ary `FORS_NODE` does NOT have a `0 b` `R0_Diag` kernel. -/
theorem refute_3wire_diag_zero_kernel :
    ¬ (∀ c0 c1 c2 : Lane,
        (mix64Star (c0, c1, c2, 0)).2.2.1 = 0 →
        (mix64Star (c0, c1, c2, 0)).2.2.2 = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
  intro h
  rcases mix64Star_3wire_diag_has_nontrivial_kernel with ⟨c0, c1, c2, hne, h2, h3⟩
  exact hne (h c0 c1 c2 h2 h3).1

/-- Refutation 4: Pure-binary 8-level FORS height `h = 8` overflows `tForsNode`'s 3-bit `h` field `[11:9]`
    and corrupts the tree-index field `[15:12]` (`(t / 2^12) % 16 ≠ i`). -/
theorem refute_tForsNode_h8_preserves_tree_index :
    ¬ (∀ J i : Nat, i < 16 → (tForsNode J i 8 0 / 2 ^ 12) % 16 = i) := by
  intro h
  have h0 := h 0 0 (by decide)
  unfold tForsNode at h0
  omega

/-- Refutation 5: Reserved bit 26 set on Core `shape4` (`268a0304`) is NOT accepted. -/
theorem refute_shape4_reserved_bit26_valid :
    unpackShape4 (u32FromLEBytes 0x26 0x8a 0x03 0x04) ≠ some shapeCore33 := by
  decide

/-- Refutation 6: `H = 41` (`[20, 21]`) is NOT accepted by `unpackShape4`. -/
theorem refute_shape4_h41_valid :
    unpackShape4 (u32FromLEBytes 0x51 0x15 0x00 0x00) = none := by
  decide

/-- Refutation 7: Unframed concatenation `ctx ++ msg` is NOT injective (proving `ctxFrame` is necessary). -/
theorem refute_unframed_concat_injective :
    ¬ (∀ ctx1 msg1 ctx2 msg2 : List UInt8, ctx1 ++ msg1 = ctx2 ++ msg2 → ctx1 = ctx2 ∧ msg1 = msg2) := by
  intro h
  have h1 := (h [1] [2] [] [1, 2] rfl).1
  cases h1

/-- Refutation 8: `AuditKey` sentinel `device_id = 0` is NEVER packable. -/
theorem refute_audit_device0_packable : ¬ (∃ m, packAuditMeta 0 7 = some m) := by
  rintro ⟨m, hm⟩
  rw [auditMeta_rejects_sentinel.1 7] at hm
  cases hm

/-- Refutation 9: `AuditKey` max counter `2^40 - 1` is NEVER packable (no wraparound). -/
theorem refute_audit_max_count_packable : ¬ (∃ m, packAuditMeta 1 (2 ^ 40 - 1) = some m) := by
  rintro ⟨m, hm⟩
  rw [auditMeta_rejects_sentinel.2 1] at hm
  cases hm

/-- Refutation 10: A `WOTS_FOLD` step tweak (`st = 32`) can NEVER collide with any lane step (`st < 32`). -/
theorem refute_wotsFold_tip_collides_lane :
    ∀ l pos p s, pos < 2 ^ 40 → p < 4 → s < 8 →
      tWotsFold l pos 32 ≠ tWotsFold l pos (8 * p + s) := by
  intro l pos p s hp hp4 hs8 heq
  have hst := wotsFold_33_tweaks_distinct hp (by omega) (by omega) heq
  omega

end Blincs20261223.Master20261223

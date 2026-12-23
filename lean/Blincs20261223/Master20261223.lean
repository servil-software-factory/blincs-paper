import Blincs20261223.ShapeAndTweaks
import Blincs20261223.WotsFold
import Blincs20261223.Fors4q
import Blincs20261223.WireAndHMsg

/-!
Blincs20261223.Master20261223 — Component Proof Summary & Kernel Refutations for BLINCS (rev 2026-12-23)

Aggregates the standalone component proofs across all 4 modules (without claiming an end-to-end
black-box MU-EUF-CMA reduction, which remains at commit `7532a57` for the v2.5 construction):
  • `ShapeAndTweaks`: `shape4` bijection, all 6 Table 13 + 6 reject shapes, 9 `< 2^58` tweaks,
    global pairwise disjointness, within-family injectivity, and all 18 Table 9 KAT tweaks;
  • `WotsFold`: 21-call 3-level 4-ary `QuadFold64` `WOTS_FOLD` tweak distinctness & target-linked SM-TCR;
  • `Fors4q`: pure 4-ary FORS (`k=16, a=8`) soundness, target-linked tree/QuadFold16/whole-forest
    SM-TCR extraction, and exact Table 6 / Table 13 / Appendix B closed-form compression counts;
  • `WireAndHMsg`: `ctxFrame`/`meta8` injectivity, byte-indexed `Parse(X)` bounds, `DeriveKeys`/
    `HPRF`/`H_MSG` tweak disjointness and collision dichotomies, `R[28:32)` grinding invariance,
    and Appendix C `AuditKey` round-trip and 6-branch classification.

Also proves 6 direct Lean 4 kernel refutations (`¬ ...` / `= none`) of broken design alternatives
and 2 universal tweak-separation invariants for `QuadFold64`.
-/

namespace Blincs20261223.Master20261223

open Blincs20261223.ShapeAndTweaks
open Blincs20261223.WotsFold
open Blincs20261223.Fors4q
open Blincs20261223.WireAndHMsg

/-- **Component Summary Theorem (`BLINCS rev 2026-12-23`):**
    Conjunction of core structural invariants across all 4 component modules. -/
theorem blincs_20261223_components_summary :
    -- (1) shape4 round-trip, locked H=33 shapes, general tweak bounds/disjointness, & 3 sample Table 9 tweaks
    --     (full Table 13, 6 reject shapes, and all 18 Table 9 tweaks are proved in ShapeAndTweaks.lean)
    (∀ s, s.Valid → unpackShape4 (packShape4 s) = some s) ∧
    (packShape4 shapeCore33  = u32FromLEBytes 0x26 0x8a 0x03 0x00 ∧ sigBytes4q shapeCore33  = 6960) ∧
    (packShape4 shapeEpoch33 = u32FromLEBytes 0x4d 0x0e 0x00 0x00 ∧ sigBytes4q shapeEpoch33 = 5936) ∧
    (∀ k : ValidTweakCall, 2 ^ 54 ≤ k.val ∧ k.val < 2 ^ 58 ∧ 64 * k.val + 31 < 2 ^ 64) ∧
    (∀ k1 k2 : ValidTweakCall, k1.family ≠ k2.family → k1.val ≠ k2.val) ∧
    (tWotsChain 1 (1000 * 256 + 123) 42 2 = 0x042000007d0f6aa ∧
     tWotsFold  1 (1000 * 256 + 123) 20   = 0x052000000fa1ed4 ∧
     tForsNode  0x12345678 5 2 13         = 0x30012345678540d) ∧
    -- (2) QuadFold64 WOTS_FOLD 21 calls & exact closed-form counts
    (wotsFoldCompsPerLayer = 21 ∧ keyGenComps 14 = 5079042 ∧
     verifyShortComps 3 33 = 451 ∧ verifyShortComps 2 33 = 341 ∧ signCorePreC3 0 = 483872) ∧
    -- (3) Wire framing, Parse(X) bounds, all 36 KDF tweak pairs distinct, & AuditKey
    (∀ ctx1 msg1 ctx2 msg2, ctx1.length ≤ 255 → ctx2.length ≤ 255 →
      ctxFrame ctx1 msg1 = ctxFrame ctx2 msg2 → ctx1 = ctx2 ∧ msg1 = msg2) ∧
    (∀ (H : Nat) (X : Digest32), (∀ i : Fin 16, (parseX H X).1 i < 256) ∧ (parseX H X).2 < 2 ^ H) ∧
    (∀ i j : Fin 9, i ≠ j → allKdfTweaks i ≠ allKdfTweaks j) ∧
    (∀ dev cnt, 1 ≤ dev → dev < 2 ^ 24 → cnt < 2 ^ 40 - 1 →
      ∃ m, packAuditMeta dev cnt = some m ∧ unpackAuditMeta m = (dev, cnt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => unpack_packShape4 s hs
  · exact ⟨locked_h33_shapes_and_4q_sizes.2.2.1, locked_h33_shapes_and_4q_sizes.2.2.2.1⟩
  · exact ⟨locked_h33_shapes_and_4q_sizes.1, locked_h33_shapes_and_4q_sizes.2.1⟩
  · exact fun k => validTweak_bounds k
  · exact fun k1 k2 hf heq => hf (tweaks_pairwise_disjoint k1 k2 heq)
  · exact ⟨table9_all_18_domain_kats.1,
           table9_all_18_domain_kats.2.2.2.1,
           table9_all_18_domain_kats.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨wotsFoldCompsPerLayer_eq_21,
           exact_20261223_compression_counts.2.2.2.2.1,
           exact_20261223_compression_counts.2.2.2.2.2.2.2.1,
           exact_20261223_compression_counts.2.2.2.2.2.2.2.2.2.1,
           exact_20261223_compression_counts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · exact fun c1 m1 c2 m2 hc1 hc2 heq => ctxFrame_injective hc1 hc2 heq
  · exact fun H X => parseX_bounds H X
  · exact deriveKeys_hprf_hmsg_tweaks_pairwise_distinct
  · exact fun dev cnt hd1 hd2 hc => auditMeta_roundtrip hd1 hd2 hc

/-! ### 6 Direct Lean 4 Kernel Refutations & 2 `QuadFold64` Tweak-Separation Invariants -/

/-- Refutation 1: Pure-binary 8-level FORS height `h = 8` overflows `tForsNode`'s 3-bit `h` field `[11:9]`
    and corrupts the tree-index field `[15:12]` (`(t / 2^12) % 16 ≠ i`). -/
theorem refute_tForsNode_h8_preserves_tree_index :
    ¬ (∀ J i : Nat, i < 16 → (tForsNode J i 8 0 / 2 ^ 12) % 16 = i) := by
  intro h
  have h0 := h 0 0 (by decide)
  unfold tForsNode at h0
  omega

/-- Refutation 2: Reserved bit 26 set on Core `shape4` (`268a0304`) is rejected (`= none`). -/
theorem refute_shape4_reserved_bit26_valid :
    unpackShape4 (u32FromLEBytes 0x26 0x8a 0x03 0x04) = none := by
  decide

/-- Refutation 3: `H = 41` (`[20, 21]`) is NOT accepted by `unpackShape4`. -/
theorem refute_shape4_h41_valid :
    unpackShape4 (u32FromLEBytes 0x51 0x15 0x00 0x00) = none := by
  decide

/-- Refutation 4: Unframed concatenation `ctx ++ msg` is NOT injective (proving `ctxFrame` is necessary). -/
theorem refute_unframed_concat_injective :
    ¬ (∀ ctx1 msg1 ctx2 msg2 : List UInt8, ctx1 ++ msg1 = ctx2 ++ msg2 → ctx1 = ctx2 ∧ msg1 = msg2) := by
  intro h
  have h1 := (h [1] [2] [] [1, 2] rfl).1
  cases h1

/-- Refutation 5: `AuditKey` sentinel `device_id = 0` is NEVER packable. -/
theorem refute_audit_device0_packable : ¬ (∃ m, packAuditMeta 0 7 = some m) := by
  rintro ⟨m, hm⟩
  rw [auditMeta_rejects_sentinel.1 7] at hm
  cases hm

/-- Refutation 6: `AuditKey` max counter `2^40 - 1` is NEVER packable (no wraparound). -/
theorem refute_audit_max_count_packable : ¬ (∃ m, packAuditMeta 1 (2 ^ 40 - 1) = some m) := by
  rintro ⟨m, hm⟩
  rw [auditMeta_rejects_sentinel.2 1] at hm
  cases hm

/-- Refutation 7: `QuadFold64` tip tweak (`st = 20`) can NEVER collide with any bottom or middle quad (`st < 20`). -/
theorem refute_wotsFold_tip_collides_lower :
    ∀ l pos st, pos < 2 ^ 40 → st < 20 →
      tWotsFold l pos 20 ≠ tWotsFold l pos st := by
  intro l pos st hp hst heq
  have h := wotsFold_21_tweaks_distinct hp (by omega) (by omega) heq
  omega

/-- Refutation 8: `QuadFold64` middle quad (`16 + m`, `m < 4`) can NEVER collide with any bottom quad (`q < 16`). -/
theorem refute_wotsFold_mid_collides_bot :
    ∀ l pos m q, pos < 2 ^ 40 → m < 4 → q < 16 →
      tWotsFold l pos (16 + m) ≠ tWotsFold l pos q := by
  intro l pos m q hp hm hq heq
  have h := wotsFold_21_tweaks_distinct hp (by omega) (by omega) heq
  omega

end Blincs20261223.Master20261223

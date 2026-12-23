import Blincs20261223.ShapeAndTweaks

/-!
Blincs20261223.WotsFold — Formal Verification of BLINCS Chained 4-Lane `WOTS_FOLD` (rev 2026-12-23)

Proves (Mathlib-free, Lean 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only):
  1. Exact 4-lane × 8-step chained fold + 1 final 4-tip fold (`wotsFold`, 33 calls/layer).
  2. Exact pairwise distinctness of all 33 tweaks `tWotsFold l pos st` (`st ∈ 0..32`), fitting
     inside `tWotsFold`'s 6-bit `st` field (`st < 64`).
  3. Target-linked SM-TCR collision extraction (`wotsFold_diff_hasTargetCol`):
     given an honest 64-endpoint WOTS vector `honY` and any distinct forged vector `altY ≠ honY`
     folding to the same 16-byte `wpk`, there exists a collision whose right-hand side is
     explicitly the honest call `(tweak, honest_input)` at either a lane step `(p < 4, s < 8)`
     (`st = 8*p + s`) or the final tip fold (`st = 32`).
-/

namespace Blincs20261223.WotsFold

open Blincs20261223.ShapeAndTweaks

/-- Abstract 16-byte node compression interface for chained 4-lane `WOTS_FOLD`:
    - `laneStep (st : Nat) (y0 y1 acc : N) : N` models `thash_block(P, y0 || y1 || acc, t_wots_fold(l, pos, st), 16)`
    - `tipFold (t0 t1 t2 t3 : N) : N` models `thash_block(P, t0 || t1 || t2 || t3, t_wots_fold(l, pos, 32), 16)`. -/
structure WotsFoldOracle (N : Type) where
  zeroNode : N
  laneStep : Nat → N → N → N → N
  tipFold  : N → N → N → N → N

/-- Prefix of `k` steps (`0 ≤ k ≤ 8`) along lane `p ∈ {0, 1, 2, 3}` of `y : Fin 64 → N`. -/
def wotsLaneGo {N : Type} (H : WotsFoldOracle N) (y : Fin 64 → N) (p : Fin 4) : Nat → N
  | 0 => H.zeroNode
  | s + 1 =>
    let acc := wotsLaneGo H y p s
    if hs : s < 8 then
      let i0 : Fin 64 := ⟨16 * p.val + 2 * s, by omega⟩
      let i1 : Fin 64 := ⟨16 * p.val + 2 * s + 1, by omega⟩
      H.laneStep (8 * p.val + s) (y i0) (y i1) acc
    else acc

/-- Final 16-byte tip of lane `p ∈ {0, 1, 2, 3}` after 8 chained steps. -/
def wotsLaneTip {N : Type} (H : WotsFoldOracle N) (y : Fin 64 → N) (p : Fin 4) : N :=
  wotsLaneGo H y p 8

/-- Full 33-call chained 4-lane `WOTS_FOLD` root `wpk` from 64 WOTS-MT endpoints `y : Fin 64 → N`. -/
def wotsFold {N : Type} (H : WotsFoldOracle N) (y : Fin 64 → N) : N :=
  H.tipFold
    (wotsLaneTip H y ⟨0, by decide⟩)
    (wotsLaneTip H y ⟨1, by decide⟩)
    (wotsLaneTip H y ⟨2, by decide⟩)
    (wotsLaneTip H y ⟨3, by decide⟩)

/-- Exact compression call count of chained 4-lane `WOTS_FOLD` per hypertree layer (`4 × 8 + 1 = 33`). -/
def wotsFoldCompsPerLayer : Nat := 4 * 8 + 1

theorem wotsFoldCompsPerLayer_eq_33 : wotsFoldCompsPerLayer = 33 := rfl

/-- All 33 tweak step indices (`0..31` lane steps, `32` tip fold) map to pairwise-distinct
    valid `tWotsFold` tweaks within the 6-bit `st` field (`st < 64`). -/
theorem wotsFold_33_tweaks_distinct {l pos st1 st2 : Nat}
    (hp : pos < 2 ^ 40) (h1 : st1 < 33) (h2 : st2 < 33)
    (heq : tWotsFold l pos st1 = tWotsFold l pos st2) : st1 = st2 :=
  (tWotsFold_injective hp (by omega) hp (by omega) heq).2.2

/-- Lane step indices `8*p + s` (`p < 4, s < 8`) are injective and strictly `< 32` (disjoint from tip `st = 32`). -/
theorem wotsFold_lane_st_inj {p1 s1 p2 s2 : Nat}
    (hs1 : s1 < 8) (hs2 : s2 < 8)
    (h : 8 * p1 + s1 = 8 * p2 + s2) : p1 = p2 ∧ s1 = s2 := by
  omega

theorem wotsFold_lane_st_lt_32 (p : Fin 4) (s : Fin 8) : 8 * p.val + s.val < 32 := by
  omega

/-- Target-linked collision witness inside chained 4-lane `WOTS_FOLD` against honest transcript `honY`:
    every witness explicitly collides with the exact honest oracle input at `(p, s)` or at `tipFold`. -/
inductive WotsFoldTargetCol {N : Type} (H : WotsFoldOracle N) (honY : Fin 64 → N) : Prop where
  | laneStep (p : Fin 4) (s : Fin 8) (alt0 alt1 altAcc : N)
      (hne : (alt0, alt1, altAcc) ≠
             (honY ⟨16 * p.val + 2 * s.val, by omega⟩,
              honY ⟨16 * p.val + 2 * s.val + 1, by omega⟩,
              wotsLaneGo H honY p s.val))
      (heq : H.laneStep (8 * p.val + s.val) alt0 alt1 altAcc =
             H.laneStep (8 * p.val + s.val)
               (honY ⟨16 * p.val + 2 * s.val, by omega⟩)
               (honY ⟨16 * p.val + 2 * s.val + 1, by omega⟩)
               (wotsLaneGo H honY p s.val))
  | tipFold (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (wotsLaneTip H honY ⟨0, by decide⟩,
              wotsLaneTip H honY ⟨1, by decide⟩,
              wotsLaneTip H honY ⟨2, by decide⟩,
              wotsLaneTip H honY ⟨3, by decide⟩))
      (heq : H.tipFold alt0 alt1 alt2 alt3 =
             H.tipFold
               (wotsLaneTip H honY ⟨0, by decide⟩)
               (wotsLaneTip H honY ⟨1, by decide⟩)
               (wotsLaneTip H honY ⟨2, by decide⟩)
               (wotsLaneTip H honY ⟨3, by decide⟩))

/-- Step-by-step induction along lane `p ∈ {0, 1, 2, 3}`:
    if forged `altY` disagrees with honest `honY` on some index `16p + j` (`j < 2*k`) yet matches
    `honY`'s accumulator at step `k ≤ 8`, then an explicit target-linked `laneStep` collision on
    lane `p` occurs at some `s < k`. -/
theorem wotsLaneGo_diff_hasTargetCol {N : Type} [DecidableEq N]
    (H : WotsFoldOracle N) (honY altY : Fin 64 → N) (p : Fin 4) :
    ∀ (k : Nat) (hk : k ≤ 8),
      (∃ (j : Nat) (hj : j < 2 * k),
        altY ⟨16 * p.val + j, by omega⟩ ≠ honY ⟨16 * p.val + j, by omega⟩) →
      wotsLaneGo H altY p k = wotsLaneGo H honY p k →
      WotsFoldTargetCol H honY
  | 0, _, ⟨_, hj, _⟩, _ => by omega
  | s + 1, hk, ⟨j, hj, hdiff⟩, heq => by
    have hs : s < 8 := by omega
    unfold wotsLaneGo at heq
    simp only [hs, dite_true] at heq
    let i0 : Fin 64 := ⟨16 * p.val + 2 * s, by omega⟩
    let i1 : Fin 64 := ⟨16 * p.val + 2 * s + 1, by omega⟩
    let accAlt := wotsLaneGo H altY p s
    let accHon := wotsLaneGo H honY p s
    by_cases htri : (altY i0, altY i1, accAlt) = (honY i0, honY i1, accHon)
    · have h0 : altY i0 = honY i0 := congrArg (fun t => t.1) htri
      have h1 : altY i1 = honY i1 := congrArg (fun t => t.2.1) htri
      have ha : accAlt = accHon   := congrArg (fun t => t.2.2) htri
      have hj_lt : j < 2 * s := by
        by_cases h2s : j = 2 * s
        · subst h2s; exact absurd h0 hdiff
        · by_cases h2s1 : j = 2 * s + 1
          · subst h2s1; exact absurd h1 hdiff
          · omega
      exact wotsLaneGo_diff_hasTargetCol H honY altY p s (by omega) ⟨j, hj_lt, hdiff⟩ ha
    · exact WotsFoldTargetCol.laneStep p ⟨s, hs⟩ (altY i0) (altY i1) accAlt htri heq

/-- **Master Target-Linked `WOTS_FOLD` TCR Extraction Theorem:**
    If a forged 64-endpoint WOTS vector `altY ≠ honY` folds to the same 16-byte `wpk` as honest
    `honY`, then there exists an explicit target-linked collision against an honest `WOTS_FOLD`
    call (either one of the 32 lane steps `(p < 4, s < 8)` or the final tip fold `st = 32`). -/
theorem wotsFold_diff_hasTargetCol {N : Type} [DecidableEq N]
    (H : WotsFoldOracle N) (honY altY : Fin 64 → N)
    (hne : ∃ i : Fin 64, altY i ≠ honY i)
    (heq : wotsFold H altY = wotsFold H honY) :
    WotsFoldTargetCol H honY := by
  rcases hne with ⟨idx, hdiff⟩
  let p0 : Fin 4 := ⟨0, by decide⟩
  let p1 : Fin 4 := ⟨1, by decide⟩
  let p2 : Fin 4 := ⟨2, by decide⟩
  let p3 : Fin 4 := ⟨3, by decide⟩
  by_cases htips :
      (wotsLaneTip H altY p0, wotsLaneTip H altY p1, wotsLaneTip H altY p2, wotsLaneTip H altY p3) =
      (wotsLaneTip H honY p0, wotsLaneTip H honY p1, wotsLaneTip H honY p2, wotsLaneTip H honY p3)
  · have ht0 : wotsLaneTip H altY p0 = wotsLaneTip H honY p0 := congrArg (fun t => t.1) htips
    have ht1 : wotsLaneTip H altY p1 = wotsLaneTip H honY p1 := congrArg (fun t => t.2.1) htips
    have ht2 : wotsLaneTip H altY p2 = wotsLaneTip H honY p2 := congrArg (fun t => t.2.2.1) htips
    have ht3 : wotsLaneTip H altY p3 = wotsLaneTip H honY p3 := congrArg (fun t => t.2.2.2) htips
    let p : Fin 4 := ⟨idx.val / 16, by omega⟩
    let j : Nat := idx.val % 16
    have hidx_eq : (⟨16 * p.val + j, by omega⟩ : Fin 64) = idx := by
      apply Fin.ext; dsimp [p, j]; omega
    have hdiff' : altY ⟨16 * p.val + j, by omega⟩ ≠ honY ⟨16 * p.val + j, by omega⟩ := by
      simpa [hidx_eq] using hdiff
    have htip_p : wotsLaneGo H altY p 8 = wotsLaneGo H honY p 8 := by
      have hpv : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 := by omega
      rcases hpv with h0 | h1 | h2 | h3
      · have : p = p0 := Fin.ext h0; rw [this]; exact ht0
      · have : p = p1 := Fin.ext h1; rw [this]; exact ht1
      · have : p = p2 := Fin.ext h2; rw [this]; exact ht2
      · have : p = p3 := Fin.ext h3; rw [this]; exact ht3
    exact wotsLaneGo_diff_hasTargetCol H honY altY p 8 (Nat.le_refl 8) ⟨j, by omega, hdiff'⟩ htip_p
  · exact WotsFoldTargetCol.tipFold
      (wotsLaneTip H altY p0) (wotsLaneTip H altY p1)
      (wotsLaneTip H altY p2) (wotsLaneTip H altY p3)
      htips heq

end Blincs20261223.WotsFold

import Blincs20261223.ShapeAndTweaks

/-!
Blincs20261223.WotsFold — Formal Verification of BLINCS 21-Call `QuadFold64` `WOTS_FOLD` (rev 2026-12-23)

Proves (Mathlib-free, Lean 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only):
  1. Exact 3-level 4-ary `QuadFold64` (`64 -> 16 -> 4 -> 1`, 21 calls/layer):
     - Bottom 16 quads (`st = 0..15`): fold 4 consecutive WOTS endpoints into 16 nodes `a[0..15]`;
     - Middle 4 quads (`st = 16..19`): fold `a[4q..4q+3]` into 4 nodes `b[0..3]`;
     - Root tip (`st = 20`): fold `b[0..3]` into the 16-byte WOTS public key `wpk`.
  2. Exact pairwise distinctness of all 21 tweaks `tWotsFold l pos st` (`st ∈ 0..20`), fitting
     inside `tWotsFold`'s 6-bit `st` field (`st < 64`).
  3. Target-linked SM-TCR collision extraction (`wotsFold_diff_hasTargetCol`):
     given an honest 64-endpoint WOTS vector `honY` and any distinct forged vector `altY ≠ honY`
     folding to the same 16-byte `wpk`, there exists a collision whose right-hand side is
     explicitly the honest call `(st, honest_quad)` at one of the 21 `QuadFold64` positions
     (`st ∈ 0..15` bottom, `st ∈ 16..19` middle, or `st = 20` root tip).
-/

namespace Blincs20261223.WotsFold

open Blincs20261223.ShapeAndTweaks

/-- Abstract 4-ary 16-byte node compression interface for `QuadFold64`:
    `fold st x0 x1 x2 x3` models `thash(P, x0 || x1 || x2 || x3, t_wots_fold(l, pos, st), 16)`. -/
def quadFold64Bot {N : Type} (fold : Nat → N → N → N → N → N) (y : Fin 64 → N) (q : Fin 16) : N :=
  fold q.val
    (y ⟨4 * q.val, by omega⟩)
    (y ⟨4 * q.val + 1, by omega⟩)
    (y ⟨4 * q.val + 2, by omega⟩)
    (y ⟨4 * q.val + 3, by omega⟩)

def quadFold64Mid {N : Type} (fold : Nat → N → N → N → N → N) (y : Fin 64 → N) (m : Fin 4) : N :=
  fold (16 + m.val)
    (quadFold64Bot fold y ⟨4 * m.val, by omega⟩)
    (quadFold64Bot fold y ⟨4 * m.val + 1, by omega⟩)
    (quadFold64Bot fold y ⟨4 * m.val + 2, by omega⟩)
    (quadFold64Bot fold y ⟨4 * m.val + 3, by omega⟩)

/-- Full 21-call 3-level 4-ary `QuadFold64` `WOTS_FOLD` root `wpk` from 64 endpoints `y : Fin 64 → N`. -/
def wotsFold {N : Type} (fold : Nat → N → N → N → N → N) (y : Fin 64 → N) : N :=
  fold 20
    (quadFold64Mid fold y ⟨0, by decide⟩)
    (quadFold64Mid fold y ⟨1, by decide⟩)
    (quadFold64Mid fold y ⟨2, by decide⟩)
    (quadFold64Mid fold y ⟨3, by decide⟩)

/-- Exact compression call count of `QuadFold64` `WOTS_FOLD` per hypertree layer (`16 + 4 + 1 = 21`). -/
def wotsFoldCompsPerLayer : Nat := 16 + 4 + 1

theorem wotsFoldCompsPerLayer_eq_21 : wotsFoldCompsPerLayer = 21 := rfl

/-- All 21 tweak step indices (`0..15` bottom, `16..19` middle, `20` tip) map to pairwise-distinct
    valid `tWotsFold` tweaks within the 6-bit `st` field (`st < 64`). -/
theorem wotsFold_21_tweaks_distinct {l pos st1 st2 : Nat}
    (hp : pos < 2 ^ 40) (h1 : st1 < 21) (h2 : st2 < 21)
    (heq : tWotsFold l pos st1 = tWotsFold l pos st2) : st1 = st2 :=
  (tWotsFold_injective hp (by omega) hp (by omega) heq).2.2

/-- Target-linked collision witness inside 21-call `QuadFold64` against honest transcript `honY`:
    every witness explicitly collides with the exact honest oracle input at `st ∈ 0..15`,
    `st ∈ 16..19`, or `st = 20`. -/
inductive WotsFoldTargetCol {N : Type} (fold : Nat → N → N → N → N → N) (honY : Fin 64 → N) : Prop where
  | botQuad (q : Fin 16) (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (honY ⟨4 * q.val, by omega⟩, honY ⟨4 * q.val + 1, by omega⟩,
              honY ⟨4 * q.val + 2, by omega⟩, honY ⟨4 * q.val + 3, by omega⟩))
      (heq : fold q.val alt0 alt1 alt2 alt3 =
             fold q.val (honY ⟨4 * q.val, by omega⟩) (honY ⟨4 * q.val + 1, by omega⟩)
                        (honY ⟨4 * q.val + 2, by omega⟩) (honY ⟨4 * q.val + 3, by omega⟩))
  | midQuad (m : Fin 4) (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (quadFold64Bot fold honY ⟨4 * m.val, by omega⟩,
              quadFold64Bot fold honY ⟨4 * m.val + 1, by omega⟩,
              quadFold64Bot fold honY ⟨4 * m.val + 2, by omega⟩,
              quadFold64Bot fold honY ⟨4 * m.val + 3, by omega⟩))
      (heq : fold (16 + m.val) alt0 alt1 alt2 alt3 =
             fold (16 + m.val)
               (quadFold64Bot fold honY ⟨4 * m.val, by omega⟩)
               (quadFold64Bot fold honY ⟨4 * m.val + 1, by omega⟩)
               (quadFold64Bot fold honY ⟨4 * m.val + 2, by omega⟩)
               (quadFold64Bot fold honY ⟨4 * m.val + 3, by omega⟩))
  | tipFold (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (quadFold64Mid fold honY ⟨0, by decide⟩,
              quadFold64Mid fold honY ⟨1, by decide⟩,
              quadFold64Mid fold honY ⟨2, by decide⟩,
              quadFold64Mid fold honY ⟨3, by decide⟩))
      (heq : fold 20 alt0 alt1 alt2 alt3 =
             fold 20
               (quadFold64Mid fold honY ⟨0, by decide⟩)
               (quadFold64Mid fold honY ⟨1, by decide⟩)
               (quadFold64Mid fold honY ⟨2, by decide⟩)
               (quadFold64Mid fold honY ⟨3, by decide⟩))

private theorem quad_diff_of_elem {N : Type} [DecidableEq N]
    {a0 a1 a2 a3 b0 b1 b2 b3 : N}
    (h : a0 ≠ b0 ∨ a1 ≠ b1 ∨ a2 ≠ b2 ∨ a3 ≠ b3) :
    (a0, a1, a2, a3) ≠ (b0, b1, b2, b3) := by
  intro heq
  rcases h with h0 | h1 | h2 | h3
  · exact h0 (congrArg (fun t => t.1) heq)
  · exact h1 (congrArg (fun t => t.2.1) heq)
  · exact h2 (congrArg (fun t => t.2.2.1) heq)
  · exact h3 (congrArg (fun t => t.2.2.2) heq)

/-- **Master Target-Linked `QuadFold64` `WOTS_FOLD` TCR Extraction Theorem:**
    If a forged 64-endpoint WOTS vector `altY ≠ honY` folds to the same 16-byte `wpk` as honest
    `honY`, then there exists an explicit target-linked collision against an honest `WOTS_FOLD`
    call at one of the 21 steps (`st ∈ 0..15`, `16..19`, or `20`). -/
theorem wotsFold_diff_hasTargetCol {N : Type} [DecidableEq N]
    (fold : Nat → N → N → N → N → N) (honY altY : Fin 64 → N)
    (hne : ∃ i : Fin 64, altY i ≠ honY i)
    (heq : wotsFold fold altY = wotsFold fold honY) :
    WotsFoldTargetCol fold honY := by
  rcases hne with ⟨idx, hdiff⟩
  let q : Fin 16 := ⟨idx.val / 4, by omega⟩
  let m : Fin 4 := ⟨q.val / 4, by omega⟩
  have hbot_ne :
      (altY ⟨4 * q.val, by omega⟩, altY ⟨4 * q.val + 1, by omega⟩,
       altY ⟨4 * q.val + 2, by omega⟩, altY ⟨4 * q.val + 3, by omega⟩) ≠
      (honY ⟨4 * q.val, by omega⟩, honY ⟨4 * q.val + 1, by omega⟩,
       honY ⟨4 * q.val + 2, by omega⟩, honY ⟨4 * q.val + 3, by omega⟩) := by
    have hrem : idx.val % 4 = 0 ∨ idx.val % 4 = 1 ∨ idx.val % 4 = 2 ∨ idx.val % 4 = 3 := by omega
    apply quad_diff_of_elem
    rcases hrem with hr | hr | hr | hr
    · left; have hi : (⟨4 * q.val, by omega⟩ : Fin 64) = idx := Fin.ext (by dsimp [q]; omega)
      simpa [hi] using hdiff
    · right; left; have hi : (⟨4 * q.val + 1, by omega⟩ : Fin 64) = idx := Fin.ext (by dsimp [q]; omega)
      simpa [hi] using hdiff
    · right; right; left; have hi : (⟨4 * q.val + 2, by omega⟩ : Fin 64) = idx := Fin.ext (by dsimp [q]; omega)
      simpa [hi] using hdiff
    · right; right; right; have hi : (⟨4 * q.val + 3, by omega⟩ : Fin 64) = idx := Fin.ext (by dsimp [q]; omega)
      simpa [hi] using hdiff
  by_cases hbq : quadFold64Bot fold altY q = quadFold64Bot fold honY q
  · exact WotsFoldTargetCol.botQuad q _ _ _ _ hbot_ne hbq
  · have hmid_ne :
        (quadFold64Bot fold altY ⟨4 * m.val, by omega⟩,
         quadFold64Bot fold altY ⟨4 * m.val + 1, by omega⟩,
         quadFold64Bot fold altY ⟨4 * m.val + 2, by omega⟩,
         quadFold64Bot fold altY ⟨4 * m.val + 3, by omega⟩) ≠
        (quadFold64Bot fold honY ⟨4 * m.val, by omega⟩,
         quadFold64Bot fold honY ⟨4 * m.val + 1, by omega⟩,
         quadFold64Bot fold honY ⟨4 * m.val + 2, by omega⟩,
         quadFold64Bot fold honY ⟨4 * m.val + 3, by omega⟩) := by
      have hrem : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
      apply quad_diff_of_elem
      rcases hrem with hr | hr | hr | hr
      · left; have hq : (⟨4 * m.val, by omega⟩ : Fin 16) = q := Fin.ext (by dsimp [m]; omega)
        simpa [hq] using hbq
      · right; left; have hq : (⟨4 * m.val + 1, by omega⟩ : Fin 16) = q := Fin.ext (by dsimp [m]; omega)
        simpa [hq] using hbq
      · right; right; left; have hq : (⟨4 * m.val + 2, by omega⟩ : Fin 16) = q := Fin.ext (by dsimp [m]; omega)
        simpa [hq] using hbq
      · right; right; right; have hq : (⟨4 * m.val + 3, by omega⟩ : Fin 16) = q := Fin.ext (by dsimp [m]; omega)
        simpa [hq] using hbq
    by_cases hmm : quadFold64Mid fold altY m = quadFold64Mid fold honY m
    · exact WotsFoldTargetCol.midQuad m _ _ _ _ hmid_ne hmm
    · have htip_ne :
          (quadFold64Mid fold altY ⟨0, by decide⟩,
           quadFold64Mid fold altY ⟨1, by decide⟩,
           quadFold64Mid fold altY ⟨2, by decide⟩,
           quadFold64Mid fold altY ⟨3, by decide⟩) ≠
          (quadFold64Mid fold honY ⟨0, by decide⟩,
           quadFold64Mid fold honY ⟨1, by decide⟩,
           quadFold64Mid fold honY ⟨2, by decide⟩,
           quadFold64Mid fold honY ⟨3, by decide⟩) := by
        have hmv : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 := by omega
        apply quad_diff_of_elem
        rcases hmv with hm0 | hm1 | hm2 | hm3
        · left; have hm' : (⟨0, by decide⟩ : Fin 4) = m := Fin.ext hm0.symm
          simpa [hm'] using hmm
        · right; left; have hm' : (⟨1, by decide⟩ : Fin 4) = m := Fin.ext hm1.symm
          simpa [hm'] using hmm
        · right; right; left; have hm' : (⟨2, by decide⟩ : Fin 4) = m := Fin.ext hm2.symm
          simpa [hm'] using hmm
        · right; right; right; have hm' : (⟨3, by decide⟩ : Fin 4) = m := Fin.ext hm3.symm
          simpa [hm'] using hmm
      exact WotsFoldTargetCol.tipFold _ _ _ _ htip_ne heq

end Blincs20261223.WotsFold

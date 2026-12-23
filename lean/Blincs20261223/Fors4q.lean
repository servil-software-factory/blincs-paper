import Blincs20261223.ShapeAndTweaks
import Blincs20261223.WotsFold

/-!
Blincs20261223.Fors4q — Formal Verification of BLINCS Pure 4-ary FORS (`k=16, a=8`) & Counts (rev 2026-12-23)

Proves (Mathlib-free, Lean 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only):
  1. Constructive 4-ary FORS tree builder (`fors4qBuild`), 12-sibling auth extractor (`fors4qAuth`),
     and exact verifier (`fors4qVerify`) for 4 pure 4-ary levels (`256 = 4^4` leaves, `208 B/tree`).
  2. Exact soundness (`fors4q_verify_eq_root`): honest `(sec, auth)` reconstructs the tree root
     for every leaf `g < 256`.
  3. Target-linked single-tree SM-TCR extraction (`fors4q_diff_eq_hasTargetCol`): any forged
     `(sec', auth')` with `sec' ≠ secrets g` matching the honest tree root yields an explicit
     collision whose right-hand side is an honest `FORS_LEAF` or `FORS_NODE` call in that tree.
  4. Target-linked `QuadFold16` TCR (`quadFold16_diff_hasTargetCol`) and full 16-tree forest TCR
     (`fors4q_forest_target_tcr`): if a forged 16-tree FORS opening differs from the honest leaf
     secret at some tree `i < 16` (`g_i < 256`) yet folds to the honest FORS root `val_0`, then
     an explicit target-linked collision exists on an honest `FORS_LEAF`, `FORS_NODE`, or `FORS_FOLD` call.
  5. Closed-form arithmetic identities matching Table 6, Table 13, and Appendix B compression counts.
-/

namespace Blincs20261223.Fors4q

open Blincs20261223.ShapeAndTweaks
open Blincs20261223.WotsFold

/-- Abstract 16-byte hash interface for a single pure 4-ary FORS tree `(J, i)`. -/
structure ForsTreeOracle (N : Type) where
  leaf : Nat → N → N
  node : Nat → Nat → N → N → N → N → N

/-- Constructive 4-ary FORS tree node at height `h ∈ 0..4` and position `u`. -/
def fors4qBuild {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N) : Nat → Nat → N
  | 0, u     => H.leaf u (secrets u)
  | h + 1, u =>
    H.node (h + 1) u
      (fors4qBuild H secrets h (4 * u))
      (fors4qBuild H secrets h (4 * u + 1))
      (fors4qBuild H secrets h (4 * u + 2))
      (fors4qBuild H secrets h (4 * u + 3))

/-- Insert computed child `y` at slot `pos ∈ 0..3` among 3 ordered siblings `(s0, s1, s2)`. -/
def placeChild4 {N : Type} (pos : Nat) (y s0 s1 s2 : N) : N × N × N × N :=
  match pos % 4 with
  | 0 => (y, s0, s1, s2)
  | 1 => (s0, y, s1, s2)
  | 2 => (s0, s1, y, s2)
  | _ => (s0, s1, s2, y)

/-- Extract the 3 ordered siblings of index `idx` at height `h` (`0..3`). -/
def sibsAt {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N) (h idx : Nat) : N × N × N :=
  let base := 4 * (idx / 4)
  match idx % 4 with
  | 0 => (fors4qBuild H secrets h (base + 1), fors4qBuild H secrets h (base + 2), fors4qBuild H secrets h (base + 3))
  | 1 => (fors4qBuild H secrets h base,       fors4qBuild H secrets h (base + 2), fors4qBuild H secrets h (base + 3))
  | 2 => (fors4qBuild H secrets h base,       fors4qBuild H secrets h (base + 1), fors4qBuild H secrets h (base + 3))
  | _ => (fors4qBuild H secrets h base,       fors4qBuild H secrets h (base + 1), fors4qBuild H secrets h (base + 2))

/-- Honest 4-level authentication path (`4 × 3 = 12` siblings = 192 B) for leaf `g`. -/
def fors4qAuth {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N) (g : Nat) : Nat → N × N × N
  | h => sibsAt H secrets h (g / 4 ^ h)

/-- Step `k` levels (`0 ≤ k ≤ 4`) up a pure 4-ary FORS tree from node `y` at leaf index `g`. -/
def fors4qVerifyGo {N : Type} (H : ForsTreeOracle N) (auth : Nat → N × N × N) (g : Nat) (y0 : N) : Nat → N
  | 0     => y0
  | k + 1 =>
    let y := fors4qVerifyGo H auth g y0 k
    let cur := g / 4 ^ k
    let (s0, s1, s2) := auth k
    let (c0, c1, c2, c3) := placeChild4 cur y s0 s1 s2
    H.node (k + 1) (cur / 4) c0 c1 c2 c3

/-- Full single-tree root verification from `(sec, auth)` at leaf index `g`. -/
def fors4qVerify {N : Type} (H : ForsTreeOracle N) (g : Nat) (sec : N) (auth : Nat → N × N × N) : N :=
  fors4qVerifyGo H auth g (H.leaf g sec) 4

private theorem placeChild4_sibsAt {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N) (h idx : Nat) :
    placeChild4 idx (fors4qBuild H secrets h idx)
      (sibsAt H secrets h idx).1 (sibsAt H secrets h idx).2.1 (sibsAt H secrets h idx).2.2 =
      (fors4qBuild H secrets h (4 * (idx / 4)),
       fors4qBuild H secrets h (4 * (idx / 4) + 1),
       fors4qBuild H secrets h (4 * (idx / 4) + 2),
       fors4qBuild H secrets h (4 * (idx / 4) + 3)) := by
  dsimp only [sibsAt, placeChild4]
  have hmod : idx % 4 < 4 := Nat.mod_lt idx (by decide)
  match hm : idx % 4 with
  | 0 =>
    have hidx : idx = 4 * (idx / 4) := by omega
    simp only; rw [← hidx]
  | 1 =>
    have hidx : idx = 4 * (idx / 4) + 1 := by omega
    simp only; rw [← hidx]
  | 2 =>
    have hidx : idx = 4 * (idx / 4) + 2 := by omega
    simp only; rw [← hidx]
  | 3 =>
    have hidx : idx = 4 * (idx / 4) + 3 := by omega
    simp only; rw [← hidx]
  | n + 4 => omega

private theorem div_pow4_succ (g k : Nat) : g / 4 ^ k / 4 = g / 4 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem fors4q_verifyGo_eq_build {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N) (g : Nat) :
    ∀ k, fors4qVerifyGo H (fors4qAuth H secrets g) g (H.leaf g (secrets g)) k =
         fors4qBuild H secrets k (g / 4 ^ k)
  | 0 => by simp [fors4qVerifyGo, fors4qBuild]
  | k + 1 => by
    unfold fors4qVerifyGo
    rw [fors4q_verifyGo_eq_build H secrets g k]
    dsimp only [fors4qAuth]
    rw [placeChild4_sibsAt H secrets k (g / 4 ^ k), div_pow4_succ]
    rfl

/-- **Exact Soundness:** For EVERY leaf `g < 256`, verifying honest `(secrets g, fors4qAuth g)`
    reconstructs the exact 4-ary tree root `fors4qBuild H secrets 4 0`. -/
theorem fors4q_verify_eq_root {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N)
    (g : Nat) (hg : g < 256) :
    fors4qVerify H g (secrets g) (fors4qAuth H secrets g) = fors4qBuild H secrets 4 0 := by
  unfold fors4qVerify
  rw [fors4q_verifyGo_eq_build H secrets g 4]
  have hz : g / 4 ^ 4 = 0 := Nat.div_eq_of_lt hg
  rw [hz]

/-- Target-linked collision witness inside a single pure 4-ary FORS tree against honest `secrets`:
    the right-hand side of every witness is explicitly the honest `FORS_LEAF` or `FORS_NODE` input. -/
inductive ForsTreeTargetCol {N : Type} (H : ForsTreeOracle N) (secrets : Nat → N) : Prop where
  | leaf (g : Nat) (hg : g < 256) (altSec : N)
      (hne : altSec ≠ secrets g)
      (heq : H.leaf g altSec = H.leaf g (secrets g))
  | node (h u : Nat) (hh1 : 1 ≤ h) (hh4 : h ≤ 4) (hu : u < 4 ^ (4 - h))
      (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (fors4qBuild H secrets (h - 1) (4 * u),
              fors4qBuild H secrets (h - 1) (4 * u + 1),
              fors4qBuild H secrets (h - 1) (4 * u + 2),
              fors4qBuild H secrets (h - 1) (4 * u + 3)))
      (heq : H.node h u alt0 alt1 alt2 alt3 =
             H.node h u
               (fors4qBuild H secrets (h - 1) (4 * u))
               (fors4qBuild H secrets (h - 1) (4 * u + 1))
               (fors4qBuild H secrets (h - 1) (4 * u + 2))
               (fors4qBuild H secrets (h - 1) (4 * u + 3)))

private theorem placeChild4_ne_of_child_ne {N : Type} (pos : Nat) (y s0 s1 s2 b0 b1 b2 b3 : N)
    (hslot : match pos % 4 with | 0 => y ≠ b0 | 1 => y ≠ b1 | 2 => y ≠ b2 | _ => y ≠ b3) :
    placeChild4 pos y s0 s1 s2 ≠ (b0, b1, b2, b3) := by
  intro heq
  dsimp only [placeChild4] at heq
  have hmod : pos % 4 < 4 := Nat.mod_lt pos (by decide)
  match hm : pos % 4 with
  | 0 => rw [hm] at hslot heq; exact hslot (congrArg (fun t => t.1) heq)
  | 1 => rw [hm] at hslot heq; exact hslot (congrArg (fun t => t.2.1) heq)
  | 2 => rw [hm] at hslot heq; exact hslot (congrArg (fun t => t.2.2.1) heq)
  | 3 => rw [hm] at hslot heq; exact hslot (congrArg (fun t => t.2.2.2) heq)
  | n + 4 => omega

private theorem fors4q_go_diff_hasTargetCol {N : Type} [DecidableEq N]
    (H : ForsTreeOracle N) (secrets : Nat → N) (auth : Nat → N × N × N)
    (g : Nat) (hg : g < 256) (y0 : N) :
    ∀ k, k ≤ 4 →
      y0 ≠ fors4qBuild H secrets 0 g →
      fors4qVerifyGo H auth g y0 k = fors4qBuild H secrets k (g / 4 ^ k) →
      ForsTreeTargetCol H secrets
  | 0, _, hne, heq => by
    simp only [fors4qVerifyGo, Nat.pow_zero, Nat.div_one] at heq
    exact absurd heq hne
  | k + 1, hk, hne, heq => by
    let y := fors4qVerifyGo H auth g y0 k
    let hon := fors4qBuild H secrets k (g / 4 ^ k)
    by_cases hy : y = hon
    · exact fors4q_go_diff_hasTargetCol H secrets auth g hg y0 k (by omega) hne hy
    · unfold fors4qVerifyGo at heq
      dsimp only at heq
      rw [div_pow4_succ] at heq
      let cur := g / 4 ^ k
      let u := g / 4 ^ (k + 1)
      have hu_eq : cur / 4 = u := div_pow4_succ g k
      have hu_lt : u < 4 ^ (4 - (k + 1)) := by
        have h4 : 4 ^ (4 - (k + 1)) * 4 ^ (k + 1) = 256 := by
          rw [← Nat.pow_add]; have hsum : 4 - (k + 1) + (k + 1) = 4 := by omega
          rw [hsum]
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 4))).mpr (by omega)
      let s0 := (auth k).1; let s1 := (auth k).2.1; let s2 := (auth k).2.2
      let c := placeChild4 cur y s0 s1 s2
      let b0 := fors4qBuild H secrets k (4 * u)
      let b1 := fors4qBuild H secrets k (4 * u + 1)
      let b2 := fors4qBuild H secrets k (4 * u + 2)
      let b3 := fors4qBuild H secrets k (4 * u + 3)
      have hslot : match cur % 4 with | 0 => y ≠ b0 | 1 => y ≠ b1 | 2 => y ≠ b2 | _ => y ≠ b3 := by
        have hmod : cur % 4 < 4 := Nat.mod_lt cur (by decide)
        match hm : cur % 4 with
        | 0 =>
          have : 4 * u = cur := by omega
          dsimp only [b0]; rw [this]; exact hy
        | 1 =>
          have : 4 * u + 1 = cur := by omega
          dsimp only [b1]; rw [this]; exact hy
        | 2 =>
          have : 4 * u + 2 = cur := by omega
          dsimp only [b2]; rw [this]; exact hy
        | 3 =>
          have : 4 * u + 3 = cur := by omega
          dsimp only [b3]; rw [this]; exact hy
        | n + 4 => omega
      have htuple_ne : c ≠ (b0, b1, b2, b3) :=
        placeChild4_ne_of_child_ne cur y s0 s1 s2 b0 b1 b2 b3 hslot
      exact ForsTreeTargetCol.node (k + 1) u (by omega) hk hu_lt
        c.1 c.2.1 c.2.2.1 c.2.2.2 htuple_ne
        (by simpa [c, cur, u, s0, s1, s2, b0, b1, b2, b3, fors4qBuild] using heq)

/-- **Master Target-Linked Single-Tree 4-ary FORS TCR Extraction:** -/
theorem fors4q_diff_eq_hasTargetCol {N : Type} [DecidableEq N]
    (H : ForsTreeOracle N) (secrets : Nat → N)
    (g : Nat) (hg : g < 256) (sec' : N) (auth' : Nat → N × N × N)
    (hsec_ne : sec' ≠ secrets g)
    (hroot_eq : fors4qVerify H g sec' auth' = fors4qBuild H secrets 4 0) :
    ForsTreeTargetCol H secrets := by
  by_cases hleaf : H.leaf g sec' = H.leaf g (secrets g)
  · exact ForsTreeTargetCol.leaf g hg sec' hsec_ne hleaf
  · have hdiv : g / 4 ^ 4 = 0 := Nat.div_eq_of_lt hg
    rw [← hdiv] at hroot_eq
    exact fors4q_go_diff_hasTargetCol H secrets auth' g hg (H.leaf g sec') 4 (Nat.le_refl 4) hleaf hroot_eq

/-! ### Target-Linked `QuadFold16` & Full 16-Tree Forest TCR Composition -/

/-- 5-call `QuadFold16` (`16 -> 4 -> 1`, tweaks `st ∈ 0..4`). -/
def quadFold16 {N : Type} (fold : Nat → N → N → N → N → N) (r : Fin 16 → N) : N :=
  let a0 := fold 0 (r ⟨0, by decide⟩)  (r ⟨1, by decide⟩)  (r ⟨2, by decide⟩)  (r ⟨3, by decide⟩)
  let a1 := fold 1 (r ⟨4, by decide⟩)  (r ⟨5, by decide⟩)  (r ⟨6, by decide⟩)  (r ⟨7, by decide⟩)
  let a2 := fold 2 (r ⟨8, by decide⟩)  (r ⟨9, by decide⟩)  (r ⟨10, by decide⟩) (r ⟨11, by decide⟩)
  let a3 := fold 3 (r ⟨12, by decide⟩) (r ⟨13, by decide⟩) (r ⟨14, by decide⟩) (r ⟨15, by decide⟩)
  fold 4 a0 a1 a2 a3

/-- Target-linked `QuadFold16` collision against honest 16-tree root vector `honR`. -/
inductive QuadFold16TargetCol {N : Type} (fold : Nat → N → N → N → N → N) (honR : Fin 16 → N) : Prop where
  | quad (q : Fin 4) (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (honR ⟨4 * q.val, by omega⟩, honR ⟨4 * q.val + 1, by omega⟩,
              honR ⟨4 * q.val + 2, by omega⟩, honR ⟨4 * q.val + 3, by omega⟩))
      (heq : fold q.val alt0 alt1 alt2 alt3 =
             fold q.val (honR ⟨4 * q.val, by omega⟩) (honR ⟨4 * q.val + 1, by omega⟩)
                        (honR ⟨4 * q.val + 2, by omega⟩) (honR ⟨4 * q.val + 3, by omega⟩))
  | tip (alt0 alt1 alt2 alt3 : N)
      (hne : (alt0, alt1, alt2, alt3) ≠
             (fold 0 (honR ⟨0, by decide⟩) (honR ⟨1, by decide⟩) (honR ⟨2, by decide⟩) (honR ⟨3, by decide⟩),
              fold 1 (honR ⟨4, by decide⟩) (honR ⟨5, by decide⟩) (honR ⟨6, by decide⟩) (honR ⟨7, by decide⟩),
              fold 2 (honR ⟨8, by decide⟩) (honR ⟨9, by decide⟩) (honR ⟨10, by decide⟩) (honR ⟨11, by decide⟩),
              fold 3 (honR ⟨12, by decide⟩) (honR ⟨13, by decide⟩) (honR ⟨14, by decide⟩) (honR ⟨15, by decide⟩)))
      (heq : fold 4 alt0 alt1 alt2 alt3 =
             fold 4
               (fold 0 (honR ⟨0, by decide⟩) (honR ⟨1, by decide⟩) (honR ⟨2, by decide⟩) (honR ⟨3, by decide⟩))
               (fold 1 (honR ⟨4, by decide⟩) (honR ⟨5, by decide⟩) (honR ⟨6, by decide⟩) (honR ⟨7, by decide⟩))
               (fold 2 (honR ⟨8, by decide⟩) (honR ⟨9, by decide⟩) (honR ⟨10, by decide⟩) (honR ⟨11, by decide⟩))
               (fold 3 (honR ⟨12, by decide⟩) (honR ⟨13, by decide⟩) (honR ⟨14, by decide⟩) (honR ⟨15, by decide⟩)))

theorem quadFold16_diff_hasTargetCol {N : Type} [DecidableEq N]
    (fold : Nat → N → N → N → N → N) (honR altR : Fin 16 → N)
    (hne : ∃ i : Fin 16, altR i ≠ honR i)
    (heq : quadFold16 fold altR = quadFold16 fold honR) :
    QuadFold16TargetCol fold honR := by
  let a0 := fold 0 (altR ⟨0, by decide⟩)  (altR ⟨1, by decide⟩)  (altR ⟨2, by decide⟩)  (altR ⟨3, by decide⟩)
  let a1 := fold 1 (altR ⟨4, by decide⟩)  (altR ⟨5, by decide⟩)  (altR ⟨6, by decide⟩)  (altR ⟨7, by decide⟩)
  let a2 := fold 2 (altR ⟨8, by decide⟩)  (altR ⟨9, by decide⟩)  (altR ⟨10, by decide⟩) (altR ⟨11, by decide⟩)
  let a3 := fold 3 (altR ⟨12, by decide⟩) (altR ⟨13, by decide⟩) (altR ⟨14, by decide⟩) (altR ⟨15, by decide⟩)
  let b0 := fold 0 (honR ⟨0, by decide⟩)  (honR ⟨1, by decide⟩)  (honR ⟨2, by decide⟩)  (honR ⟨3, by decide⟩)
  let b1 := fold 1 (honR ⟨4, by decide⟩)  (honR ⟨5, by decide⟩)  (honR ⟨6, by decide⟩)  (honR ⟨7, by decide⟩)
  let b2 := fold 2 (honR ⟨8, by decide⟩)  (honR ⟨9, by decide⟩)  (honR ⟨10, by decide⟩) (honR ⟨11, by decide⟩)
  let b3 := fold 3 (honR ⟨12, by decide⟩) (honR ⟨13, by decide⟩) (honR ⟨14, by decide⟩) (honR ⟨15, by decide⟩)
  by_cases ht : (a0, a1, a2, a3) = (b0, b1, b2, b3)
  · rcases hne with ⟨⟨iv, hiv⟩, hdiff⟩
    have ha0 : a0 = b0 := congrArg (fun t => t.1) ht
    have ha1 : a1 = b1 := congrArg (fun t => t.2.1) ht
    have ha2 : a2 = b2 := congrArg (fun t => t.2.2.1) ht
    have ha3 : a3 = b3 := congrArg (fun t => t.2.2.2) ht
    match iv, hiv with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      refine QuadFold16TargetCol.quad ⟨0, by decide⟩ _ _ _ _ ?_ ha0
      intro h; apply hdiff; first | exact congrArg (fun t => t.1) h | exact congrArg (fun t => t.2.1) h | exact congrArg (fun t => t.2.2.1) h | exact congrArg (fun t => t.2.2.2) h
    | 4, _ | 5, _ | 6, _ | 7, _ =>
      refine QuadFold16TargetCol.quad ⟨1, by decide⟩ _ _ _ _ ?_ ha1
      intro h; apply hdiff; first | exact congrArg (fun t => t.1) h | exact congrArg (fun t => t.2.1) h | exact congrArg (fun t => t.2.2.1) h | exact congrArg (fun t => t.2.2.2) h
    | 8, _ | 9, _ | 10, _ | 11, _ =>
      refine QuadFold16TargetCol.quad ⟨2, by decide⟩ _ _ _ _ ?_ ha2
      intro h; apply hdiff; first | exact congrArg (fun t => t.1) h | exact congrArg (fun t => t.2.1) h | exact congrArg (fun t => t.2.2.1) h | exact congrArg (fun t => t.2.2.2) h
    | 12, _ | 13, _ | 14, _ | 15, _ =>
      refine QuadFold16TargetCol.quad ⟨3, by decide⟩ _ _ _ _ ?_ ha3
      intro h; apply hdiff; first | exact congrArg (fun t => t.1) h | exact congrArg (fun t => t.2.1) h | exact congrArg (fun t => t.2.2.1) h | exact congrArg (fun t => t.2.2.2) h
    | _ + 16, h => omega
  · exact QuadFold16TargetCol.tip a0 a1 a2 a3 ht heq

/-- Full 16-tree FORS forest target-linked collision witness: either a tree collision at some
    tree `i < 16` or a `QuadFold16` collision against the honest 16-tree root vector. -/
inductive ForsForestTargetCol {N : Type}
    (trees : Fin 16 → ForsTreeOracle N)
    (fold : Nat → N → N → N → N → N)
    (secrets : Fin 16 → Nat → N) : Prop where
  | treeCol (i : Fin 16) (col : ForsTreeTargetCol (trees i) (secrets i))
  | foldCol (col : QuadFold16TargetCol fold (fun i => fors4qBuild (trees i) (secrets i) 4 0))

/-- **Master Whole-Forest 4-ary FORS Target-Linked TCR Extraction:**
    If a forged 16-tree FORS opening `(sec', auth')` at leaf indices `g_i < 256` disagrees with
    the honest secret at some tree `i < 16` (`sec' i ≠ secrets i (g i)`) yet folds through
    `QuadFold16` to the honest FORS root `val_0`, then an explicit target-linked collision exists
    against an honest `FORS_LEAF`, `FORS_NODE`, or `FORS_FOLD` call. -/
theorem fors4q_forest_target_tcr {N : Type} [DecidableEq N]
    (trees : Fin 16 → ForsTreeOracle N)
    (fold : Nat → N → N → N → N → N)
    (secrets : Fin 16 → Nat → N)
    (g : Fin 16 → Nat) (hg : ∀ i, g i < 256)
    (sec' : Fin 16 → N) (auth' : Fin 16 → Nat → N × N × N)
    (hdiff : ∃ i : Fin 16, sec' i ≠ secrets i (g i))
    (hval0 : quadFold16 fold (fun i => fors4qVerify (trees i) (g i) (sec' i) (auth' i)) =
             quadFold16 fold (fun i => fors4qBuild (trees i) (secrets i) 4 0)) :
    ForsForestTargetCol trees fold secrets := by
  let altR : Fin 16 → N := fun i => fors4qVerify (trees i) (g i) (sec' i) (auth' i)
  let honR : Fin 16 → N := fun i => fors4qBuild (trees i) (secrets i) 4 0
  rcases hdiff with ⟨i, hsec_ne⟩
  by_cases hri : altR i = honR i
  · exact ForsForestTargetCol.treeCol i
      (fors4q_diff_eq_hasTargetCol (trees i) (secrets i) (g i) (hg i) (sec' i) (auth' i) hsec_ne hri)
  · exact ForsForestTargetCol.foldCol
      (quadFold16_diff_hasTargetCol fold honR altR ⟨i, hri⟩ hval0)

/-! ### Exact Closed-Form Compression-Count Identities (Table 6, Table 13, Appendix B) -/

def fors4qVerifyComps : Nat := 16 * (1 + 4) + 5
def fors4qSignComps   : Nat := 16 * (128 + 256 + (64 + 16 + 4 + 1)) + 5
def wotsPkComps       : Nat := 32 + 256 + wotsFoldCompsPerLayer
def wotsSignOnlyComps : Nat := 32 + 167
def wotsVerifyComps   : Nat := 89 + wotsFoldCompsPerLayer
def htTreeComps (h : Nat) : Nat := (2 ^ h) * wotsPkComps + (2 ^ h - 1)
def keyGenComps (hTop : Nat) : Nat := 3 + htTreeComps hTop
def verifyCoreComps (d H : Nat) : Nat := fors4qVerifyComps + d * wotsVerifyComps + H
def verifyShortComps (d H : Nat) : Nat := 3 + verifyCoreComps d H
def signCorePreC3 (hMin : Nat) : Nat :=
  let base := 3 + 3 + fors4qSignComps + htTreeComps 9 + htTreeComps 10 + wotsSignOnlyComps
  if hMin = 0 then base else base - wotsSignOnlyComps + htTreeComps hMin

theorem exact_20261223_compression_counts :
    fors4qVerifyComps = 85 ∧
    fors4qSignComps   = 7509 ∧
    wotsPkComps       = 309 ∧
    wotsVerifyComps   = 110 ∧
    keyGenComps 14    = 5079042 ∧
    keyGenComps 8     = 79362 ∧
    verifyCoreComps 3 33  = 448 ∧
    verifyShortComps 3 33 = 451 ∧
    verifyCoreComps 2 33  = 338 ∧
    verifyShortComps 2 33 = 341 ∧
    verifyShortComps 1 8  = 206 ∧
    verifyShortComps 1 14 = 212 ∧
    verifyShortComps 2 21 = 329 ∧
    verifyShortComps 4 40 = 568 ∧
    signCorePreC3 0  = 483872 ∧
    signCorePreC3 1  = 484292 ∧
    signCorePreC3 5  = 493592 ∧
    signCorePreC3 7  = 523352 ∧
    signCorePreC3 14 = 5562712 ∧
    htTreeComps 19   = 162529279 ∧
    (3 + 3 + fors4qSignComps + wotsSignOnlyComps + wotsSignOnlyComps = 7913) ∧
    (7913 + 33 = 7946) ∧
    (7913 + 2 * (wotsPkComps + 1) = 8533) := by
  decide

end Blincs20261223.Fors4q

/-!
Blincs20261223.Mix64Star — Formal Verification of BLINCS `Mix64*` (rev 2026-12-23)

Proves (Mathlib-free, Lean 4.36.0, zero `sorry`, zero `native_decide`, standard axioms only):
  1. Exact 16-XOR byte-aligned `Mix64*` definition over `4 × BitVec 128` matching `BLINCS_SPEC.tex` §1.
  2. Explicit algebraic inverse `mix64StarInv` and unconditional two-sided bijection (`mix64Star_bijective`).
  3. Exact `F_2`-linearity (`mix64Star_xor`) and zero preservation (`mix64Star_zero`, backing `0xE:2 AK`).
  4. General Freshman's-Dream invertibility over `F_2[x]/(x^16 + 1)` on byte rotations (`BitVec 128`):
     every odd-weight byte-rotation polynomial has trivial kernel.
  5. Exact zero-kernel theorems for `Mix64*`:
       • 1-child (`c1 = c2 = c3 = 0`): every output lane `a0, a1, a2, a3` individually has trivial kernel.
       • 2-child (`c2 = c3 = 0`): both `R0_Col = (a0, a1)` and `R0_Diag = (a2, a3)` have trivial kernel.
  6. All 3 normative `blincs_kat.json` `Mix64*` test vectors proved by kernel `rfl`.
-/

namespace Blincs20261223.Mix64Star

abbrev Lane := BitVec 128
abbrev Block64 := Lane × Lane × Lane × Lane

/-- Byte-level left rotation `rol_b(x, s)` on a 16-byte little-endian lane (`BitVec 128`). -/
def rolB (x : Lane) (s : Nat) : Lane :=
  x.rotateLeft (8 * s)

@[simp] theorem rolB_zero (s : Nat) : rolB 0#128 s = 0#128 := by
  ext i hi
  simp only [rolB, BitVec.getElem_rotateLeft]
  split <;> simp

@[simp] theorem rolB_zero' (s : Nat) : rolB (0 : Lane) s = 0 :=
  rolB_zero s

@[simp] theorem rolB_s0 (x : Lane) : rolB x 0 = x := by
  ext i hi
  simp [rolB, BitVec.getElem_rotateLeft]

theorem rolB_mod16 (x : Lane) (s : Nat) : rolB x s = rolB x (s % 16) := by
  ext i hi
  simp only [rolB, BitVec.getElem_rotateLeft]
  have h1 : 8 * s % 128 = 8 * (s % 16) % 128 := by omega
  split <;> split <;> (try omega) <;> (congr 1; omega)

theorem rolB_xor (x y : Lane) (s : Nat) :
    rolB (x ^^^ y) s = rolB x s ^^^ rolB y s := by
  ext i hi
  simp only [rolB, BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

theorem rolB_rolB (x : Lane) (r s : Nat) :
    rolB (rolB x r) s = rolB x (r + s) := by
  ext i hi
  simp only [rolB, BitVec.getElem_rotateLeft]
  split <;> split <;> split <;> (try rfl) <;> (congr 1; omega)

theorem rolB_comm (x : Lane) (r s : Nat) :
    rolB (rolB x r) s = rolB (rolB x s) r := by
  rw [rolB_rolB, rolB_rolB, Nat.add_comm]

theorem lane_xor_cancel_l (a b : Lane) : a ^^^ b ^^^ a = b := by
  rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem lane_xor_cancel_r (a b : Lane) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem lane_xor_eq_zero_iff (a b : Lane) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simp [BitVec.xor_assoc] at this
    exact this
  · intro h; subst h; simp

/-! ### Part 1: Exact `Mix64*` Definition, Inverse, Bijection, Linearity -/

/-- Exact 16-XOR byte-aligned `Mix64*` (`{7, 12}` in `a1`, locked 2026-12-23) from `BLINCS_SPEC.tex` §1. -/
def mix64Star (b : Block64) : Block64 :=
  let (c0, c1, c2, c3) := b
  let a2 := c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1
  let a3 := c3 ^^^ rolB c0 8 ^^^ c1
  let a0 := c0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15
               ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15
  let a1 := c1 ^^^ rolB a2 7 ^^^ rolB a2 12
               ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10
  (a0, a1, a2, a3)

/-- Explicit algebraic inverse of `Mix64*`. -/
def mix64StarInv (a : Block64) : Block64 :=
  let (a0, a1, a2, a3) := a
  let c0 := a0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15
               ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15
  let c1 := a1 ^^^ rolB a2 7 ^^^ rolB a2 12
               ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10
  let c2 := a2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1
  let c3 := a3 ^^^ rolB c0 8 ^^^ c1
  (c0, c1, c2, c3)

private theorem lane_z_l (x : Lane) : (0 : Lane) ^^^ x = x := BitVec.zero_xor
private theorem lane_z_r (x : Lane) : x ^^^ (0 : Lane) = x := BitVec.xor_zero

private theorem xor7_inv (x u1 u2 u3 u4 u5 u6 : Lane) :
    (x ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 ^^^ u6)
      ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 ^^^ u6 = x := by
  ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem xor6_inv (x u1 u2 u3 u4 u5 : Lane) :
    (x ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5)
      ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 = x := by
  ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem xor4_inv (x u1 u2 u3 : Lane) :
    (x ^^^ u1 ^^^ u2 ^^^ u3) ^^^ u1 ^^^ u2 ^^^ u3 = x := by
  ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem xor3_inv (x u1 u2 : Lane) :
    (x ^^^ u1 ^^^ u2) ^^^ u1 ^^^ u2 = x := by
  ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]

theorem mix64Star_left_inv (b : Block64) : mix64StarInv (mix64Star b) = b := by
  rcases b with ⟨c0, c1, c2, c3⟩
  dsimp only [mix64Star, mix64StarInv]
  have hc0 : (c0 ^^^ rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 6 ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 13 ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 15 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 7 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 11 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 15) ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 6 ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 13 ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 15 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 7 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 11 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 15 = c0 := xor7_inv _ _ _ _ _ _ _
  have hc1 : (c1 ^^^ rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 7 ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 12 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 1 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 5 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 10) ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 7 ^^^
              rolB (c2 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) 12 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 1 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 5 ^^^
              rolB (c3 ^^^ rolB c0 8 ^^^ c1) 10 = c1 := xor6_inv _ _ _ _ _ _
  rw [hc0, hc1, xor4_inv, xor3_inv]

theorem mix64Star_right_inv (a : Block64) : mix64Star (mix64StarInv a) = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  dsimp only [mix64Star, mix64StarInv]
  have ha2 : ((a2 ^^^
              (a0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15 ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15) ^^^
              rolB (a1 ^^^ rolB a2 7 ^^^ rolB a2 12 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10) 4 ^^^
              rolB (a1 ^^^ rolB a2 7 ^^^ rolB a2 12 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10) 1) ^^^
              (a0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15 ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15) ^^^
              rolB (a1 ^^^ rolB a2 7 ^^^ rolB a2 12 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10) 4 ^^^
              rolB (a1 ^^^ rolB a2 7 ^^^ rolB a2 12 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10) 1) = a2 :=
    xor4_inv _ _ _ _
  have ha3 : ((a3 ^^^
              rolB (a0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15 ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15) 8 ^^^
              (a1 ^^^ rolB a2 7 ^^^ rolB a2 12 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10)) ^^^
              rolB (a0 ^^^ rolB a2 6 ^^^ rolB a2 13 ^^^ rolB a2 15 ^^^ rolB a3 7 ^^^ rolB a3 11 ^^^ rolB a3 15) 8 ^^^
              (a1 ^^^ rolB a2 7 ^^^ rolB a2 12 ^^^ rolB a3 1 ^^^ rolB a3 5 ^^^ rolB a3 10)) = a3 :=
    xor3_inv _ _ _
  rw [ha2, ha3, xor7_inv, xor6_inv]

/-- Unconditional two-sided bijection on all `2^512` 64-byte blocks. -/
theorem mix64Star_bijective :
    (∀ x y, mix64Star x = mix64Star y → x = y) ∧ (∀ a, ∃ b, mix64Star b = a) :=
  ⟨fun _ _ h => by have := congrArg mix64StarInv h; rwa [mix64Star_left_inv, mix64Star_left_inv] at this,
   fun a => ⟨mix64StarInv a, mix64Star_right_inv a⟩⟩

/-- Zero-block preservation (backing `0xE:2 AK` note in `BLINCS_SPEC.tex` Appendix C). -/
theorem mix64Star_zero : mix64Star (0, 0, 0, 0) = (0, 0, 0, 0) := rfl

def xorBlock64 (x y : Block64) : Block64 :=
  (x.1 ^^^ y.1, x.2.1 ^^^ y.2.1, x.2.2.1 ^^^ y.2.2.1, x.2.2.2 ^^^ y.2.2.2)

private theorem xor_dist2 (a b c d : Lane) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ext i hi; simp [Bool.xor_left_comm]

private theorem xor_dist3 (a1 a2 a3 b1 b2 b3 : Lane) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) = (a1 ^^^ a2 ^^^ a3) ^^^ (b1 ^^^ b2 ^^^ b3) := by
  rw [xor_dist2 a1 b1 a2 b2, xor_dist2 (a1 ^^^ a2) (b1 ^^^ b2) a3 b3]

private theorem xor_dist4 (a1 a2 a3 a4 b1 b2 b3 b4 : Lane) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^ (a4 ^^^ b4) =
      (a1 ^^^ a2 ^^^ a3 ^^^ a4) ^^^ (b1 ^^^ b2 ^^^ b3 ^^^ b4) := by
  rw [xor_dist3 a1 a2 a3 b1 b2 b3, xor_dist2 (a1 ^^^ a2 ^^^ a3) (b1 ^^^ b2 ^^^ b3) a4 b4]

private theorem xor_dist6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Lane) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^ (a4 ^^^ b4) ^^^ (a5 ^^^ b5) ^^^ (a6 ^^^ b6) =
      (a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5 ^^^ a6) ^^^ (b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5 ^^^ b6) := by
  rw [xor_dist4 a1 a2 a3 a4 b1 b2 b3 b4,
      xor_dist2 (a1 ^^^ a2 ^^^ a3 ^^^ a4) (b1 ^^^ b2 ^^^ b3 ^^^ b4) a5 b5,
      xor_dist2 (a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5) (b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5) a6 b6]

private theorem xor_dist7 (a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : Lane) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^ (a4 ^^^ b4) ^^^ (a5 ^^^ b5) ^^^ (a6 ^^^ b6) ^^^ (a7 ^^^ b7) =
      (a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5 ^^^ a6 ^^^ a7) ^^^ (b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5 ^^^ b6 ^^^ b7) := by
  rw [xor_dist6 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6,
      xor_dist2 (a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5 ^^^ a6) (b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5 ^^^ b6) a7 b7]

/-- Exact `F_2`-linearity of `Mix64*`. -/
theorem mix64Star_xor (x y : Block64) :
    mix64Star (xorBlock64 x y) = xorBlock64 (mix64Star x) (mix64Star y) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  dsimp only [mix64Star, xorBlock64]
  have ha2 : (x2 ^^^ y2) ^^^ (x0 ^^^ y0) ^^^ rolB (x1 ^^^ y1) 4 ^^^ rolB (x1 ^^^ y1) 1 =
      (x2 ^^^ x0 ^^^ rolB x1 4 ^^^ rolB x1 1) ^^^ (y2 ^^^ y0 ^^^ rolB y1 4 ^^^ rolB y1 1) := by
    simp only [rolB_xor]; exact xor_dist4 _ _ _ _ _ _ _ _
  have ha3 : (x3 ^^^ y3) ^^^ rolB (x0 ^^^ y0) 8 ^^^ (x1 ^^^ y1) =
      (x3 ^^^ rolB x0 8 ^^^ x1) ^^^ (y3 ^^^ rolB y0 8 ^^^ y1) := by
    simp only [rolB_xor]; exact xor_dist3 _ _ _ _ _ _
  rw [ha2, ha3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
  · simp only [rolB_xor]; exact xor_dist7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [rolB_xor]; exact xor_dist6 _ _ _ _ _ _ _ _ _ _ _ _

/-! ### Part 2: Freshman's-Dream Invertibility Over `F_2[x]/(x^16 + 1)` & Zero-Kernel Theorems -/

def evalPoly : List Nat → Lane → Lane
  | [], _ => 0
  | s :: ss, x => rolB x s ^^^ evalPoly ss x

@[simp] theorem evalPoly_nil (x : Lane) : evalPoly [] x = 0 := rfl
@[simp] theorem evalPoly_cons (s : Nat) (ss : List Nat) (x : Lane) :
    evalPoly (s :: ss) x = rolB x s ^^^ evalPoly ss x := rfl

@[simp] theorem evalPoly_zero (p : List Nat) : evalPoly p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons s ss ih => rw [evalPoly_cons, rolB_zero', ih, lane_z_r]

theorem evalPoly_xor (p : List Nat) (x y : Lane) :
    evalPoly p (x ^^^ y) = evalPoly p x ^^^ evalPoly p y := by
  induction p with
  | nil => simp
  | cons s ss ih =>
    simp only [evalPoly_cons, rolB_xor, ih]
    exact xor_dist2 _ _ _ _

theorem evalPoly_rolB_comm (p : List Nat) (x : Lane) (s : Nat) :
    evalPoly p (rolB x s) = rolB (evalPoly p x) s := by
  induction p with
  | nil => exact (rolB_zero' s).symm
  | cons r rs ih => simp only [evalPoly_cons, rolB_xor, ih, rolB_comm]

/-- Applying `p` twice squares the polynomial in char 2 (`(∑ x^{s_i})^2 = ∑ x^{2 s_i}`). -/
theorem evalPoly_twice (p : List Nat) (x : Lane) :
    evalPoly p (evalPoly p x) = evalPoly (p.map (2 * ·)) x := by
  induction p with
  | nil => rfl
  | cons s ss ih =>
    simp only [evalPoly_cons, List.map_cons, evalPoly_xor, rolB_xor, evalPoly_rolB_comm,
               rolB_rolB, ih]
    have h2 : s + s = 2 * s := by omega
    rw [h2]
    ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]

def iterPoly : Nat → List Nat → Lane → Lane
  | 0, _, x => x
  | n + 1, p, x => evalPoly p (iterPoly n p x)

theorem iterPoly_zero_input (n : Nat) (p : List Nat) : iterPoly n p 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterPoly, ih, evalPoly_zero]

private theorem iterPoly_add (p : List Nat) (m n : Nat) (y : Lane) :
    iterPoly (m + n) p y = iterPoly m p (iterPoly n p y) := by
  induction m with
  | zero => simp [iterPoly]
  | succ m ih => rw [Nat.succ_add, iterPoly, ih]; rfl

theorem iterPoly_pow2 (k : Nat) (p : List Nat) (x : Lane) :
    iterPoly (2 ^ k) p x = evalPoly (p.map (2 ^ k * ·)) x := by
  induction k generalizing p x with
  | zero =>
    change evalPoly p x = evalPoly (p.map (1 * ·)) x
    congr 1
    induction p with
    | nil => rfl
    | cons a as ih =>
      show a :: as = (1 * a) :: as.map (1 * ·)
      rw [Nat.one_mul, ← ih]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [hpow, iterPoly_add, ih, ih, evalPoly_twice]
    congr 1
    clear ih x hpow
    induction p with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, iha⟩
      rw [Nat.add_mul, Nat.two_mul]

theorem evalPoly_16mul_odd (p : List Nat) (hodd : p.length % 2 = 1) (x : Lane) :
    evalPoly (p.map (16 * ·)) x = x := by
  have aux : ∀ (l : List Nat),
      evalPoly (l.map (16 * ·)) x = if l.length % 2 = 1 then x else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, evalPoly_cons, ih, List.length_cons]
      have hrot : rolB x (16 * a) = x := by
        rw [rolB_mod16, Nat.mul_mod_right, rolB_s0]
      rw [hrot]
      by_cases h : as.length % 2 = 1
      · have h2 : (as.length + 1) % 2 ≠ 1 := by omega
        simp [h, h2]
      · have h2 : (as.length + 1) % 2 = 1 := by omega
        simp [h, h2]
  rw [aux p]
  simp [hodd]

/-- Every odd-weight byte-rotation polynomial over `F_2[x]/(x^16+1)` has trivial kernel on `BitVec 128`. -/
theorem odd_poly_trivial_kernel (p : List Nat) (hodd : p.length % 2 = 1) (x : Lane)
    (h0 : evalPoly p x = 0) : x = 0 := by
  have h16 : iterPoly 16 p x = 0 := by
    have hstep : ∀ n, iterPoly (n + 1) p x = 0 := by
      intro n
      induction n with
      | zero => exact h0
      | succ k ih =>
        show evalPoly p (iterPoly (k + 1) p x) = 0
        rw [ih, evalPoly_zero]
    exact hstep 15
  have hpow : iterPoly 16 p x = evalPoly (p.map (16 * ·)) x := iterPoly_pow2 4 p x
  rw [hpow, evalPoly_16mul_odd p hodd x] at h16
  exact h16

/-- 1-child (`c1 = c2 = c3 = 0`): EVERY output lane `(a0, a1, a2, a3)` individually has trivial kernel. -/
theorem mix64Star_1child_no_silent_lane (c0 : Lane) :
    let (a0, a1, a2, a3) := mix64Star (c0, 0, 0, 0)
    (a0 = 0 → c0 = 0) ∧ (a1 = 0 → c0 = 0) ∧ (a2 = 0 → c0 = 0) ∧ (a3 = 0 → c0 = 0) := by
  dsimp only [mix64Star]
  simp only [rolB_zero', lane_z_l, lane_z_r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha0
    have heq : evalPoly [0, 3, 6, 7, 13] c0 = 0 := by
      rw [← ha0]
      simp only [evalPoly_cons, evalPoly_nil, lane_z_r, rolB_s0, rolB_rolB]
      have h15 : rolB c0 (8 + 7) = rolB c0 15 := rfl
      have h19 : rolB c0 (8 + 11) = rolB c0 3 := by rw [rolB_mod16, rolB_mod16]
      have h23 : rolB c0 (8 + 15) = rolB c0 7 := by rw [rolB_mod16, rolB_mod16]
      rw [h15, h19, h23]
      ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
    exact odd_poly_trivial_kernel [0, 3, 6, 7, 13] rfl c0 heq
  · intro ha1
    have heq : evalPoly [2, 7, 9, 12, 13] c0 = 0 := by
      rw [← ha1]
      simp only [evalPoly_cons, evalPoly_nil, lane_z_r, rolB_rolB]
      have h9  : rolB c0 (8 + 1)  = rolB c0 9  := rfl
      have h13 : rolB c0 (8 + 5)  = rolB c0 13 := rfl
      have h18 : rolB c0 (8 + 10) = rolB c0 2  := by rw [rolB_mod16, rolB_mod16]
      rw [h9, h13, h18]
      ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
    exact odd_poly_trivial_kernel [2, 7, 9, 12, 13] rfl c0 heq
  · intro ha2; exact ha2
  · intro ha3
    have := congrArg (fun z => rolB z 8) ha3
    rw [rolB_rolB, rolB_zero'] at this
    have h16 : rolB c0 (8 + 8) = c0 := by rw [rolB_mod16]; simp
    rwa [h16] at this

/-- 2-child (`c2 = c3 = 0`): `R0_Diag = (a2, a3)` has trivial kernel (`c0 = c1 = 0`). -/
theorem mix64Star_2child_diag_trivial_kernel (c0 c1 : Lane)
    (h2 : (mix64Star (c0, c1, 0, 0)).2.2.1 = 0)
    (h3 : (mix64Star (c0, c1, 0, 0)).2.2.2 = 0) :
    c0 = 0 ∧ c1 = 0 := by
  dsimp only [mix64Star] at h2 h3
  simp only [lane_z_l] at h2 h3
  have hc1 : c1 = rolB c0 8 := (lane_xor_eq_zero_iff (rolB c0 8) c1).mp h3 |>.symm
  rw [hc1] at h2
  have heq : evalPoly [0, 9, 12] c0 = 0 := by
    rw [← h2]
    simp only [evalPoly_cons, evalPoly_nil, lane_z_r, rolB_s0, rolB_rolB]
    ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
  have hc0 : c0 = 0 := odd_poly_trivial_kernel [0, 9, 12] rfl c0 heq
  exact ⟨hc0, by rw [hc1, hc0, rolB_zero']⟩

/-- `F_2[x]/(x^16 + 1)` action on `BitVec 128` via a 16-bit shift mask. -/
def evalMaskGo : Nat → BitVec 16 → Lane → Lane
  | 0, _, _ => 0
  | n + 1, m, x => (if m.getLsbD n then rolB x n else 0) ^^^ evalMaskGo n m x

def evalMask (m : BitVec 16) (x : Lane) : Lane := evalMaskGo 16 m x

def maskMulGo : Nat → BitVec 16 → BitVec 16 → BitVec 16
  | 0, _, _ => 0#16
  | n + 1, a, b => (if a.getLsbD n then b.rotateLeft n else 0#16) ^^^ maskMulGo n a b

def maskMul (a b : BitVec 16) : BitVec 16 := maskMulGo 16 a b

theorem evalMaskGo_zero_m (n : Nat) (x : Lane) : evalMaskGo n 0#16 x = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [evalMaskGo, ih]

theorem evalMask_zero_m (x : Lane) : evalMask 0#16 x = 0 := evalMaskGo_zero_m 16 x

theorem evalMaskGo_zero_x (n : Nat) (m : BitVec 16) : evalMaskGo n m 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold evalMaskGo
    rw [ih, rolB_zero', lane_z_r]
    split <;> rfl

theorem evalMask_zero_x (m : BitVec 16) : evalMask m 0 = 0 := evalMaskGo_zero_x 16 m

theorem evalMask_one (x : Lane) : evalMask 0x0001#16 x = x := by
  simp [evalMask, evalMaskGo]

theorem evalMaskGo_xor_x (n : Nat) (m : BitVec 16) (x y : Lane) :
    evalMaskGo n m (x ^^^ y) = evalMaskGo n m x ^^^ evalMaskGo n m y := by
  induction n with
  | zero => simp [evalMaskGo]
  | succ k ih =>
    unfold evalMaskGo
    rw [ih]
    cases h : m.getLsbD k
    · simp
    · simp only [ite_true, rolB_xor]; exact xor_dist2 _ _ _ _

theorem evalMask_xor_x (m : BitVec 16) (x y : Lane) :
    evalMask m (x ^^^ y) = evalMask m x ^^^ evalMask m y := evalMaskGo_xor_x 16 m x y

theorem evalMaskGo_xor_m (n : Nat) (m1 m2 : BitVec 16) (x : Lane) :
    evalMaskGo n (m1 ^^^ m2) x = evalMaskGo n m1 x ^^^ evalMaskGo n m2 x := by
  induction n with
  | zero => simp [evalMaskGo]
  | succ k ih =>
    unfold evalMaskGo
    rw [ih, BitVec.getLsbD_xor]
    cases h1 : m1.getLsbD k <;> cases h2 : m2.getLsbD k <;> simp
    · ext i hi; simp [Bool.xor_left_comm]
    · rw [BitVec.xor_assoc]
    · have := xor_dist2 (rolB x k) (evalMaskGo k m1 x) (rolB x k) (evalMaskGo k m2 x)
      rw [BitVec.xor_self, BitVec.zero_xor] at this
      exact this.symm

theorem evalMask_xor_m (m1 m2 : BitVec 16) (x : Lane) :
    evalMask (m1 ^^^ m2) x = evalMask m1 x ^^^ evalMask m2 x := evalMaskGo_xor_m 16 m1 m2 x

def xorSumGo : Nat → (Nat → Lane) → Lane
  | 0, _ => 0
  | n + 1, f => f n ^^^ xorSumGo n f

private theorem xorSumGo_congr (n : Nat) (f g : Nat → Lane) (h : ∀ k < n, f k = g k) :
    xorSumGo n f = xorSumGo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorSumGo
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem xorSumGo_tail (n : Nat) (f : Nat → Lane) :
    xorSumGo (n + 1) f = xorSumGo n (fun k => f (k + 1)) ^^^ f 0 := by
  induction n with
  | zero => simp [xorSumGo, BitVec.xor_comm]
  | succ k ih =>
    show f (k + 1) ^^^ xorSumGo (k + 1) f = (f (k + 1) ^^^ xorSumGo k (fun j => f (j + 1))) ^^^ f 0
    rw [ih, BitVec.xor_assoc]

private theorem xor16_shift1 (f : Nat → Lane) :
    xorSumGo 16 (fun k => f ((k + 1) % 16)) = xorSumGo 16 f := by
  show f 0 ^^^ xorSumGo 15 (fun k => f ((k + 1) % 16)) = xorSumGo 16 f
  rw [xorSumGo_congr 15 (fun k => f ((k + 1) % 16)) (fun k => f (k + 1))
        (fun k hk => by congr 1; exact Nat.mod_eq_of_lt (by omega))]
  rw [xorSumGo_tail 15 f, BitVec.xor_comm]

/-- Re-index the 16-term XOR sum by ANY cyclic shift `r`. -/
private theorem xor16_shift (f : Nat → Lane) (r : Nat) :
    xorSumGo 16 (fun k => f ((k + r) % 16)) = xorSumGo 16 f := by
  induction r with
  | zero =>
    exact xorSumGo_congr 16 _ _ (fun k hk => by congr 1; exact Nat.mod_eq_of_lt (by omega))
  | succ r ih =>
    have hstep : xorSumGo 16 (fun k => f ((k + (r + 1)) % 16)) =
        xorSumGo 16 (fun k => f ((((k + 1) % 16) + r) % 16)) :=
      xorSumGo_congr 16 _ _ (fun k _ => by congr 1; omega)
    rw [hstep, xor16_shift1 (fun j => f ((j + r) % 16)), ih]

private theorem evalMask_rot_step (b : BitVec 16) (r : Nat) (hr : r < 16) (x : Lane) :
    rolB (evalMask b x) r = evalMask (b.rotateLeft r) x := by
  have h1 : ∀ n, rolB (evalMaskGo n b x) r =
      xorSumGo n (fun k => if b.getLsbD k then rolB x ((k + r) % 16) else 0) := by
    intro n; induction n with
    | zero => simp [evalMaskGo, xorSumGo]
    | succ k ih =>
      unfold evalMaskGo xorSumGo
      rw [rolB_xor, ih]
      congr 1
      by_cases h : b.getLsbD k
      · simp only [h, ite_true, rolB_rolB]; exact rolB_mod16 x (k + r)
      · simp [h]
  have hbr : ∀ s, s < 16 → (b.rotateLeft r).getLsbD s = b.getLsbD ((s + 16 - r) % 16) := by
    intro s hs
    rw [BitVec.getLsbD_eq_getElem hs, BitVec.getElem_rotateLeft]
    have hrm : r % 16 = r := Nat.mod_eq_of_lt hr
    have h2 : (if h' : s < r % 16 then b[16 - r % 16 + s] else b[s - r % 16]) =
              b[(s + 16 - r) % 16]'(by omega) := by
      split <;> (congr 1; omega)
    rw [h2, ← BitVec.getLsbD_eq_getElem (by omega)]
  have h2 : ∀ n, n ≤ 16 → evalMaskGo n (b.rotateLeft r) x =
      xorSumGo n (fun k => if b.getLsbD ((k + 16 - r) % 16) then rolB x k else 0) := by
    intro n hn; induction n with
    | zero => rfl
    | succ k ih =>
      unfold evalMaskGo xorSumGo
      rw [hbr k (by omega), ih (by omega)]
  unfold evalMask
  rw [h1 16, h2 16 (Nat.le_refl 16)]
  let f : Nat → Lane := fun t => if b.getLsbD ((t + 16 - r) % 16) then rolB x t else 0
  rw [xorSumGo_congr 16
        (fun k => if b.getLsbD k then rolB x ((k + r) % 16) else 0)
        (fun k => f ((k + r) % 16))
        (fun k hk => by
          dsimp only [f]
          have hidx : ((k + r) % 16 + 16 - r) % 16 = k := by omega
          rw [hidx])]
  exact xor16_shift f r

theorem evalMask_mul (a b : BitVec 16) (x : Lane) :
    evalMask (maskMul a b) x = evalMask a (evalMask b x) := by
  have h : ∀ n, n ≤ 16 → evalMask (maskMulGo n a b) x = evalMaskGo n a (evalMask b x) := by
    intro n hn; induction n with
    | zero => exact evalMask_zero_m x
    | succ k ih =>
      unfold maskMulGo evalMaskGo
      rw [evalMask_xor_m, ih (by omega)]
      congr 1
      cases ha : a.getLsbD k
      · simp [evalMask_zero_m]
      · simp only [ite_true]; exact (evalMask_rot_step b k (by omega) x).symm
  exact h 16 (Nat.le_refl 16)

private theorem evalMask_0012 (x : Lane) : evalMask 0x0012#16 x = rolB x 4 ^^^ rolB x 1 := by
  simp [evalMask, evalMaskGo]
private theorem evalMask_0100 (x : Lane) : evalMask 0x0100#16 x = rolB x 8 := by
  simp [evalMask, evalMaskGo]
private theorem evalMask_a040 (x : Lane) :
    evalMask 0xa040#16 x = rolB x 15 ^^^ (rolB x 13 ^^^ rolB x 6) := by
  simp [evalMask, evalMaskGo]
private theorem evalMask_8880 (x : Lane) :
    evalMask 0x8880#16 x = rolB x 15 ^^^ (rolB x 11 ^^^ rolB x 7) := by
  simp [evalMask, evalMaskGo]
private theorem evalMask_1080 (x : Lane) :
    evalMask 0x1080#16 x = rolB x 12 ^^^ rolB x 7 := by
  simp [evalMask, evalMaskGo]
private theorem evalMask_0422 (x : Lane) :
    evalMask 0x0422#16 x = rolB x 10 ^^^ (rolB x 5 ^^^ rolB x 1) := by
  simp [evalMask, evalMaskGo]

/-- 2-child (`c2 = c3 = 0`): `R0_Col = (a0, a1)` has trivial kernel (`c0 = c1 = 0`).
    For `Mix64* {7, 12}`: `det = 0x3f1a#16`, `detInv = 0xb987#16` in `F_2[x]/(x^16 + 1)`. -/
theorem mix64Star_2child_col_trivial_kernel (c0 c1 : Lane)
    (h0 : (mix64Star (c0, c1, 0, 0)).1 = 0)
    (h1 : (mix64Star (c0, c1, 0, 0)).2.1 = 0) :
    c0 = 0 ∧ c1 = 0 := by
  have ha2 : (mix64Star (c0, c1, 0, 0)).2.2.1 = evalMask 0x0001#16 c0 ^^^ evalMask 0x0012#16 c1 := by
    rw [evalMask_one, evalMask_0012]; dsimp only [mix64Star]; rw [lane_z_l, BitVec.xor_assoc]
  have ha3 : (mix64Star (c0, c1, 0, 0)).2.2.2 = evalMask 0x0100#16 c0 ^^^ evalMask 0x0001#16 c1 := by
    rw [evalMask_0100, evalMask_one]; dsimp only [mix64Star]; rw [lane_z_l]
  have hp0 : (mix64Star (c0, c1, 0, 0)).1
      = evalMask 0x0001#16 c0
        ^^^ evalMask 0xa040#16 (mix64Star (c0, c1, 0, 0)).2.2.1
        ^^^ evalMask 0x8880#16 (mix64Star (c0, c1, 0, 0)).2.2.2 := by
    rw [evalMask_one, evalMask_a040, evalMask_8880]
    dsimp only [mix64Star]
    generalize (0 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) = u
    generalize (0 ^^^ rolB c0 8 ^^^ c1) = v
    ext i hi; simp [Bool.xor_comm]
  have hp1 : (mix64Star (c0, c1, 0, 0)).2.1
      = evalMask 0x0001#16 c1
        ^^^ evalMask 0x1080#16 (mix64Star (c0, c1, 0, 0)).2.2.1
        ^^^ evalMask 0x0422#16 (mix64Star (c0, c1, 0, 0)).2.2.2 := by
    rw [evalMask_one, evalMask_1080, evalMask_0422]
    dsimp only [mix64Star]
    generalize (0 ^^^ c0 ^^^ rolB c1 4 ^^^ rolB c1 1) = u
    generalize (0 ^^^ rolB c0 8 ^^^ c1) = v
    ext i hi; simp [Bool.xor_comm]
  have heq0 : evalMask 0x20c9#16 c0 ^^^ evalMask 0xcc0b#16 c1 = 0 := by
    rw [← h0, hp0, ha2, ha3]
    simp only [evalMask_xor_x, ← evalMask_mul]
    have hm0 : (0x0001#16 ^^^ maskMul 0xa040#16 0x0001#16 ^^^ maskMul 0x8880#16 0x0100#16) = 0x20c9#16 := rfl
    have hm1 : (maskMul 0xa040#16 0x0012#16 ^^^ maskMul 0x8880#16 0x0001#16) = 0xcc0b#16 := rfl
    rw [← hm0, ← hm1, evalMask_xor_m, evalMask_xor_m, evalMask_xor_m]
    ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
  have heq1 : evalMask 0x3284#16 c0 ^^^ evalMask 0x2d22#16 c1 = 0 := by
    rw [← h1, hp1, ha2, ha3]
    simp only [evalMask_xor_x, ← evalMask_mul]
    have hm0 : (maskMul 0x1080#16 0x0001#16 ^^^ maskMul 0x0422#16 0x0100#16) = 0x3284#16 := rfl
    have hm1 : (0x0001#16 ^^^ maskMul 0x1080#16 0x0012#16 ^^^ maskMul 0x0422#16 0x0001#16) = 0x2d22#16 := rfl
    rw [← hm0, ← hm1, evalMask_xor_m, evalMask_xor_m, evalMask_xor_m]
    ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
  have hdet0 : evalMask 0x3f1a#16 c0 = 0 := by
    have t1 := congrArg (evalMask 0x2d22#16) heq0
    have t2 := congrArg (evalMask 0xcc0b#16) heq1
    simp only [evalMask_xor_x, evalMask_zero_x, ← evalMask_mul] at t1 t2
    have hcomb : (evalMask (maskMul 0x2d22#16 0x20c9#16) c0 ^^^ evalMask (maskMul 0x2d22#16 0xcc0b#16) c1)
        ^^^ (evalMask (maskMul 0xcc0b#16 0x3284#16) c0 ^^^ evalMask (maskMul 0xcc0b#16 0x2d22#16) c1) = 0 := by
      rw [t1, t2]; simp
    have hcomm : maskMul 0x2d22#16 0xcc0b#16 = maskMul 0xcc0b#16 0x2d22#16 := rfl
    have hdetm : (maskMul 0x2d22#16 0x20c9#16 ^^^ maskMul 0xcc0b#16 0x3284#16) = 0x3f1a#16 := rfl
    rw [← hdetm, evalMask_xor_m]
    rw [hcomm] at hcomb
    rw [← hcomb]
    ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
  have hc0 : c0 = 0 := by
    have := congrArg (evalMask 0xb987#16) hdet0
    rw [← evalMask_mul, evalMask_zero_x] at this
    have hinv : maskMul 0xb987#16 0x3f1a#16 = 0x0001#16 := rfl
    rwa [hinv, evalMask_one] at this
  have hdet1 : evalMask 0x3f1a#16 c1 = 0 := by
    have t1 := congrArg (evalMask 0x3284#16) heq0
    have t2 := congrArg (evalMask 0x20c9#16) heq1
    simp only [evalMask_xor_x, evalMask_zero_x, ← evalMask_mul] at t1 t2
    have hcomb : (evalMask (maskMul 0x3284#16 0x20c9#16) c0 ^^^ evalMask (maskMul 0x3284#16 0xcc0b#16) c1)
        ^^^ (evalMask (maskMul 0x20c9#16 0x3284#16) c0 ^^^ evalMask (maskMul 0x20c9#16 0x2d22#16) c1) = 0 := by
      rw [t1, t2]; simp
    have hcomm : maskMul 0x3284#16 0x20c9#16 = maskMul 0x20c9#16 0x3284#16 := rfl
    have hdetm : (maskMul 0x3284#16 0xcc0b#16 ^^^ maskMul 0x20c9#16 0x2d22#16) = 0x3f1a#16 := rfl
    rw [← hdetm, evalMask_xor_m]
    rw [hcomm] at hcomb
    rw [← hcomb]
    ext i hi; simp [Bool.xor_comm, Bool.xor_left_comm]
  have hc1 : c1 = 0 := by
    have := congrArg (evalMask 0xb987#16) hdet1
    rw [← evalMask_mul, evalMask_zero_x] at this
    have hinv : maskMul 0xb987#16 0x3f1a#16 = 0x0001#16 := rfl
    rwa [hinv, evalMask_one] at this
  exact ⟨hc0, hc1⟩

/-- **Chained 4-lane `WOTS_FOLD` step white-box theorem (fixed accumulator):**
    For ANY fixed chaining accumulator `acc : Lane` in slot `c_2` (`c_3 = 0`, all-zero at `s = 0`
    and hashed for `s ≥ 1`), varying the two raw wire endpoints `(c0, c1)` has a `0 b` Round-0
    linear differential kernel in BOTH `R0_Col = (a0, a1)` and `R0_Diag = (a2, a3)`. -/
theorem mix64Star_wotsFold_step_zero_kernel_fixed_acc (acc c0 c1 c0' c1' : Lane) :
    (((mix64Star (c0, c1, acc, 0)).1 = (mix64Star (c0', c1', acc, 0)).1 ∧
      (mix64Star (c0, c1, acc, 0)).2.1 = (mix64Star (c0', c1', acc, 0)).2.1) →
      c0 = c0' ∧ c1 = c1') ∧
    (((mix64Star (c0, c1, acc, 0)).2.2.1 = (mix64Star (c0', c1', acc, 0)).2.2.1 ∧
      (mix64Star (c0, c1, acc, 0)).2.2.2 = (mix64Star (c0', c1', acc, 0)).2.2.2) →
      c0 = c0' ∧ c1 = c1') := by
  have hdiff : mix64Star (c0 ^^^ c0', c1 ^^^ c1', 0, 0) =
      xorBlock64 (mix64Star (c0, c1, acc, 0)) (mix64Star (c0', c1', acc, 0)) := by
    have hxor := mix64Star_xor (c0, c1, acc, 0) (c0', c1', acc, 0)
    have hacc : acc ^^^ acc = (0 : Lane) := BitVec.xor_self
    have hz : (0 : Lane) ^^^ (0 : Lane) = (0 : Lane) := BitVec.xor_self
    dsimp only [xorBlock64] at hxor
    rw [hacc, hz] at hxor
    exact hxor
  constructor
  · rintro ⟨h0, h1⟩
    have hz0 : (mix64Star (c0 ^^^ c0', c1 ^^^ c1', 0, 0)).1 = 0 := by
      rw [hdiff]; dsimp only [xorBlock64]; rw [h0]; exact BitVec.xor_self
    have hz1 : (mix64Star (c0 ^^^ c0', c1 ^^^ c1', 0, 0)).2.1 = 0 := by
      rw [hdiff]; dsimp only [xorBlock64]; rw [h1]; exact BitVec.xor_self
    have ⟨d0, d1⟩ := mix64Star_2child_col_trivial_kernel (c0 ^^^ c0') (c1 ^^^ c1') hz0 hz1
    exact ⟨(lane_xor_eq_zero_iff c0 c0').mp d0, (lane_xor_eq_zero_iff c1 c1').mp d1⟩
  · rintro ⟨h2, h3⟩
    have hz2 : (mix64Star (c0 ^^^ c0', c1 ^^^ c1', 0, 0)).2.2.1 = 0 := by
      rw [hdiff]; dsimp only [xorBlock64]; rw [h2]; exact BitVec.xor_self
    have hz3 : (mix64Star (c0 ^^^ c0', c1 ^^^ c1', 0, 0)).2.2.2 = 0 := by
      rw [hdiff]; dsimp only [xorBlock64]; rw [h3]; exact BitVec.xor_self
    have ⟨d0, d1⟩ := mix64Star_2child_diag_trivial_kernel (c0 ^^^ c0') (c1 ^^^ c1') hz2 hz3
    exact ⟨(lane_xor_eq_zero_iff c0 c0').mp d0, (lane_xor_eq_zero_iff c1 c1').mp d1⟩

/-- Contrast witness (3-wire 4-ary `FORS_NODE` verification absorbs 3 raw wire siblings = 48 B
    and admits a nontrivial Round-0 kernel, whereas 2-wire `WOTS_FOLD` steps at fixed `acc` do not):
    explicit nonzero `(c0, c1, c2, 0)` annihilating `R0_Col = (a0, a1)`. -/
theorem mix64Star_3wire_col_has_nontrivial_kernel :
    ∃ c0 c1 c2 : Lane,
      c0 ≠ 0 ∧
      (mix64Star (c0, c1, c2, 0)).1 = 0 ∧
      (mix64Star (c0, c1, c2, 0)).2.1 = 0 :=
  ⟨0x01000001010100010001010001010100#128,
   0x01010100010100010001010101010000#128,
   0x01000001000000000001000101000000#128,
   by decide, rfl, rfl⟩

/-- Explicit nonzero 3-wire `(c0, c1, c2, 0)` annihilating `R0_Diag = (a2, a3)`. -/
theorem mix64Star_3wire_diag_has_nontrivial_kernel :
    ∃ c0 c1 c2 : Lane,
      c0 ≠ 0 ∧
      (mix64Star (c0, c1, c2, 0)).2.2.1 = 0 ∧
      (mix64Star (c0, c1, c2, 0)).2.2.2 = 0 :=
  ⟨0x00000000000000000000000000000001#128,
   0x00000000000000010000000000000000#128,
   0x00000001000001000000000000000001#128,
   by decide, rfl, rfl⟩

/-! ### Part 3: Normative `blincs_kat.json` `Mix64*` KATs Proved by Kernel `rfl` -/

theorem mix64Star_kat_sequential :
    mix64Star
      (0x0f0e0d0c0b0a09080706050403020100#128,
       0x1f1e1d1c1b1a19181716151413121110#128,
       0x2f2e2d2c2b2a29282726252423222120#128,
       0x3f3e3d3c3b3a39383736353433323130#128)
    =
      (0x0a060e0a0a0e060a0a060e0a0a0e060a#128,
       0x383c383c38343834383c383c38343834#128,
       0x252725232d2f2d23252725232d2f2d23#128,
       0x27262524232221202f2e2d2c2b2a2928#128) := rfl

theorem mix64Star_kat_unpatterned :
    mix64Star
      (0xc475b07c32f7a99271202eee3f5bb2ce#128,
       0x1d0d82df4eb8b52c6a004f34b2246688#128,
       0x58f63c62490643721b5a8ca64304602c#128,
       0xabd0d14da514d0cf123ed45666653f98#128)
    =
      (0xe851f1f2e73f68dc80fe1ffef51c571b#128,
       0xc755fcd1af3a932f633c37ba8a3c902b#128,
       0xdfb9e67ca94489bed811f0724534d820#128,
       0xc7fd7d7cd4f7d72dbc4b2b1ee6b6f082#128) := rfl

theorem mix64Star_kat_padded16 :
    mix64Star
      (0x1f1e1d1c1b1a19181716151413121110#128, 0#128, 0#128, 0#128)
    =
      (0x101b16191c17121518131e11141f1a1d#128,
       0x121d18131e19141f1a15101b16111c17#128,
       0x1f1e1d1c1b1a19181716151413121110#128,
       0x17161514131211101f1e1d1c1b1a1918#128) := rfl

end Blincs20261223.Mix64Star

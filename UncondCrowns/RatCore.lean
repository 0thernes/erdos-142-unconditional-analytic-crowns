/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Module 0 (Core Arithmetic & Analytic Infrastructure):
Zero-Mathlib exact ordered rational arithmetic (`QRat`), exact Gaussian
rationals (`QGauss = ℚ[i]`), exact finite sums over `Fin n`, Cauchy–Schwarz,
averaging / pigeonhole, and constructive first-quadrant rational square roots
and power-of-two roots of unity without `π`, `Real`, `Complex`, or `Float`.
-/

namespace UncondCrowns

/-! ## Section 1: Exact Unnormalized Ordered Rationals (`QRat`) -/

/-- Exact rational fraction `num / den` with positive denominator `den > 0`. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRat

def ofInt (n : Int) : QRat := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩
def zero : QRat := ofNat 0
def one : QRat := ofNat 1
def mkFrac (n : Int) (d : Nat) (hd : 0 < d) : QRat := ⟨n, d, hd⟩

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRat) : QRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : QRat) : QRat :=
  ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

def sq (a : QRat) : QRat := mul a a

/-- Exact value equivalence `a ≈ b` (`a.num * b.den = b.num * a.den`). -/
def eqv (a b : QRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact rational `≤`. -/
def le (a b : QRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Exact rational `<`. -/
def lt (a b : QRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance {n : Nat} : OfNat QRat n := ⟨ofNat n⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

infix:50 " ≈q " => eqv

/-- Rational reciprocal for positive denominators (`a > 0`). -/
def invPos (a : QRat) (ha : (0 : QRat) < a) : QRat :=
  ⟨(a.den : Int), a.num.natAbs, by
    change (0 : Int) * (a.den : Int) < a.num * (1 : Int) at ha
    omega⟩

/-- Rational division by a positive `QRat`. -/
def divPos (a b : QRat) (hb : (0 : QRat) < b) : QRat := a * invPos b hb

/-- Denominator as a positive integer. -/
theorem den_int_pos (a : QRat) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_refl (a : QRat) : a ≈q a := rfl

theorem eqv_symm {a b : QRat} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : QRat} (h1 : a ≈q b) (h2 : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_int_pos b)
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem le_of_eqv {a b : QRat} (h : a ≈q b) : a ≤ b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  unfold eqv at h; omega

theorem eqv_of_le_le {a b : QRat} (h1 : a ≤ b) (h2 : b ≤ a) : a ≈q b := by
  unfold eqv
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (a.den : Int) ≤ a.num * (b.den : Int) at h2
  omega

theorem le_trans {a b c : QRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.le_trans m1 (hmid ▸ m2)
  exact Int.le_of_mul_le_mul_right hcomb hb

theorem lt_of_lt_of_le {a b c : QRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.lt_of_lt_of_le m1 (hmid ▸ m2)
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hb)

theorem lt_of_le_of_lt {a b c : QRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) < c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.lt_of_le_of_lt m1 (hmid ▸ m2)
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hb)

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_total (a b : QRat) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem not_lt_of_le {a b : QRat} (h : a ≤ b) : ¬ (b < a) := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change ¬ (b.num * (a.den : Int) < a.num * (b.den : Int))
  omega

theorem zero_le_iff (a : QRat) : (0 : QRat) ≤ a ↔ (0 : Int) ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  omega

theorem zero_lt_iff (a : QRat) : (0 : QRat) < a ↔ (0 : Int) < a.num := by
  change (0 : Int) * (a.den : Int) < a.num * (1 : Int) ↔ 0 < a.num
  omega

theorem ofNat_le_iff (m n : Nat) : (ofNat m) ≤ (ofNat n) ↔ m ≤ n := by
  change (m : Int) * 1 ≤ (n : Int) * 1 ↔ m ≤ n
  omega

theorem ofNat_lt_iff (m n : Nat) : (ofNat m) < (ofNat n) ↔ m < n := by
  change (m : Int) * 1 < (n : Int) * 1 ↔ m < n
  omega

theorem add_comm_eqv (a b : QRat) : a + b ≈q b + a := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den, Int.add_comm]

theorem add_assoc_eqv (a b c : QRat) : (a + b) + c ≈q a + (b + c) := by
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
          (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc]
  congr 1
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  have h1 : b.num * ((a.den : Int) * (c.den : Int)) = b.num * ((c.den : Int) * (a.den : Int)) := by ac_rfl
  have h2 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * ((b.den : Int) * (a.den : Int)) := by ac_rfl
  rw [h1, h2]; omega

theorem add_zero_eqv (a : QRat) : a + 0 ≈q a := by
  change (a.num * 1 + 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_add_eqv (a : QRat) : 0 + a ≈q a :=
  eqv_trans (add_comm_eqv 0 a) (add_zero_eqv a)

theorem add_neg_eqv (a : QRat) : a + (-a) ≈q 0 := by
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * 1 = 0 * ((a.den * a.den : Nat) : Int)
  rw [← Int.add_mul, Int.add_right_neg]
  simp

theorem mul_comm_eqv (a b : QRat) : a * b ≈q b * a := by
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_assoc_eqv (a b c : QRat) : (a * b) * c ≈q a * (b * c) := by
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_one_eqv (a : QRat) : a * 1 ≈q a := by
  change (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem one_mul_eqv (a : QRat) : 1 * a ≈q a :=
  eqv_trans (mul_comm_eqv 1 a) (mul_one_eqv a)

theorem mul_zero_eqv (a : QRat) : a * 0 ≈q 0 := by
  change (a.num * 0) * 1 = 0 * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_mul_eqv (a : QRat) : 0 * a ≈q 0 :=
  eqv_trans (mul_comm_eqv 0 a) (mul_zero_eqv a)

theorem mul_add_eqv (a b c : QRat) : a * (b + c) ≈q a * b + a * c := by
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
          (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         (a.num * b.num * ((a.den * c.den : Nat) : Int) +
          a.num * c.num * ((a.den * b.den : Nat) : Int)) *
          ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    ac_rfl
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    ac_rfl
  rw [h1, h2]

theorem add_mul_eqv (a b c : QRat) : (a + b) * c ≈q a * c + b * c := by
  have h1 := mul_comm_eqv (a + b) c
  have h2 := mul_add_eqv c a b
  have h3 : c * a + c * b ≈q a * c + b * c := by
    have ha := mul_comm_eqv c a
    have hb := mul_comm_eqv c b
    unfold eqv at *
    change (c.num * a.num * ((c.den * b.den : Nat) : Int) +
            c.num * b.num * ((c.den * a.den : Nat) : Int)) *
            (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
           (a.num * c.num * ((b.den * c.den : Nat) : Int) +
            b.num * c.num * ((a.den * c.den : Nat) : Int)) *
            (((c.den * a.den) * (c.den * b.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    have t1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * c.num * ((b.den : Int) * (c.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int))) := by ac_rfl
    have t2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) * ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * c.num * ((a.den : Int) * (c.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int))) := by ac_rfl
    rw [t1, t2]
  exact eqv_trans (eqv_trans h1 h2) h3

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha := Int.le_of_lt (den_int_pos a)
  have hb := Int.le_of_lt (den_int_pos b)
  have hc := Int.le_of_lt (den_int_pos c)
  have hd := Int.le_of_lt (den_int_pos d)
  have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have p2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]
  exact Int.add_le_add p1 p2

theorem add_lt_add_of_le_of_lt {a b c d : QRat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) < d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have hd := den_int_pos d
  have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hc hd))
  have p2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) <
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos ha hb)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]
  omega

theorem neg_le_neg {a b : QRat} (h : a ≤ b) : -b ≤ -a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem sub_nonneg_iff (a b : QRat) : (0 : QRat) ≤ a - b ↔ b ≤ a := by
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤
         (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * 1 ↔
         b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  rw [Int.neg_mul]
  omega

theorem sub_pos_iff (a b : QRat) : (0 : QRat) < a - b ↔ b < a := by
  change (0 : Int) * ((a.den * b.den : Nat) : Int) <
         (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * 1 ↔
         b.num * (a.den : Int) < a.num * (b.den : Int)
  rw [Int.neg_mul]
  omega

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (hc : (0 : QRat) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  rw [zero_le_iff] at hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change c.num * a.num * ((c.den * b.den : Nat) : Int) ≤
         c.num * b.num * ((c.den * a.den : Nat) : Int)
  have hcd := Int.le_of_lt (den_int_pos c)
  have hmul := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hc hcd)
  simp only [Int.natCast_mul]
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact hmul

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (hc : (0 : QRat) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c :=
  le_trans (le_of_eqv (mul_comm_eqv a c))
    (le_trans (mul_le_mul_of_nonneg_left hc h) (le_of_eqv (mul_comm_eqv c b)))

theorem mul_lt_mul_of_pos_left {a b c : QRat} (hc : (0 : QRat) < c) (h : a < b) :
    c * a < c * b := by
  rw [zero_lt_iff] at hc
  change a.num * (b.den : Int) < b.num * (a.den : Int) at h
  change c.num * a.num * ((c.den * b.den : Nat) : Int) <
         c.num * b.num * ((c.den * a.den : Nat) : Int)
  have hcd := den_int_pos c
  have hmul := Int.mul_lt_mul_of_pos_left h (Int.mul_pos hc hcd)
  simp only [Int.natCast_mul]
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact hmul

theorem mul_nonneg {a b : QRat} (ha : (0 : QRat) ≤ a) (hb : (0 : QRat) ≤ b) : (0 : QRat) ≤ a * b := by
  rw [zero_le_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : QRat} (ha : (0 : QRat) < a) (hb : (0 : QRat) < b) : (0 : QRat) < a * b := by
  rw [zero_lt_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem sq_nonneg (a : QRat) : (0 : QRat) ≤ a * a := by
  rw [zero_le_iff]
  change (0 : Int) ≤ a.num * a.num
  by_cases h : (0 : Int) ≤ a.num
  · exact Int.mul_nonneg h h
  · have h2 : (0 : Int) ≤ -a.num := by omega
    rw [← Int.neg_mul_neg]; exact Int.mul_nonneg h2 h2

theorem mul_invPos_eqv (a : QRat) (ha : (0 : QRat) < a) : a * invPos a ha ≈q 1 := by
  rw [zero_lt_iff] at ha
  change (a.num * (a.den : Int)) * 1 = 1 * ((a.den * a.num.natAbs : Nat) : Int)
  have hnat : (a.num.natAbs : Int) = a.num := by omega
  simp only [Int.natCast_mul, hnat, Int.one_mul, Int.mul_one]
  rw [Int.mul_comm]

theorem invPos_mul_eqv (a : QRat) (ha : (0 : QRat) < a) : invPos a ha * a ≈q 1 :=
  eqv_trans (mul_comm_eqv _ _) (mul_invPos_eqv a ha)

theorem invPos_pos (a : QRat) (ha : (0 : QRat) < a) : (0 : QRat) < invPos a ha := by
  rw [zero_lt_iff]
  exact den_int_pos a

theorem divPos_mul_eqv (a b : QRat) (hb : (0 : QRat) < b) : divPos a b hb * b ≈q a := by
  unfold divPos
  exact eqv_trans (mul_assoc_eqv a (invPos b hb) b)
    (eqv_trans (by
      have h := invPos_mul_eqv b hb
      unfold eqv at h ⊢
      change (a.num * (invPos b hb * b).num) * (a.den : Int) =
             a.num * ((a.den * (invPos b hb * b).den : Nat) : Int)
      change (invPos b hb * b).num * 1 = 1 * ((invPos b hb * b).den : Int) at h
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul] at h ⊢
      rw [h]; ac_rfl) (eqv_refl a))

theorem eqv_add_congr {a a' b b' : QRat} (ha : a ≈q a') (hb : b ≈q b') : a + b ≈q a' + b' :=
  eqv_of_le_le (add_le_add (le_of_eqv ha) (le_of_eqv hb))
    (add_le_add (le_of_eqv (eqv_symm ha)) (le_of_eqv (eqv_symm hb)))

theorem eqv_mul_congr {a a' b b' : QRat} (ha : a ≈q a') (hb : b ≈q b') : a * b ≈q a' * b' := by
  unfold eqv at *
  change a.num * b.num * ((a'.den * b'.den : Nat) : Int) =
         a'.num * b'.num * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  calc
    a.num * b.num * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem eqv_neg_congr {a a' : QRat} (ha : a ≈q a') : -a ≈q -a' := by
  unfold eqv at *
  change (-a.num) * (a'.den : Int) = (-a'.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem eqv_sub_congr {a a' b b' : QRat} (ha : a ≈q a') (hb : b ≈q b') : a - b ≈q a' - b' :=
  eqv_add_congr ha (eqv_neg_congr hb)

theorem le_of_eqv_left {a a' b : QRat} (h : a ≈q a') (hle : a' ≤ b) : a ≤ b :=
  le_trans (le_of_eqv h) hle

theorem le_of_eqv_right {a b b' : QRat} (h : b ≈q b') (hle : a ≤ b') : a ≤ b :=
  le_trans hle (le_of_eqv (eqv_symm h))

theorem abs_nonneg (a : QRat) : (0 : QRat) ≤ a.abs := by
  rw [zero_le_iff]; exact Int.natCast_nonneg _

theorem le_abs_self (a : QRat) : a ≤ a.abs := by
  change a.num * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (den_int_pos a))

theorem neg_le_abs_self (a : QRat) : -a ≤ a.abs := by
  change (-a.num) * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (den_int_pos a))

theorem abs_le_iff (a b : QRat) : a.abs ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  change (a.num.natAbs : Int) * (b.den : Int) ≤ b.num * (a.den : Int) ↔
         (-b.num) * (a.den : Int) ≤ a.num * (b.den : Int) ∧
         a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  have hbd := den_int_pos b
  constructor
  · intro h
    have h1 : a.num * (b.den : Int) ≤ (a.num.natAbs : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hbd)
    have h2 : (-a.num) * (b.den : Int) ≤ (a.num.natAbs : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hbd)
    rw [Int.neg_mul] at h2 ⊢
    omega
  · rintro ⟨h1, h2⟩
    by_cases hsign : (0 : Int) ≤ a.num
    · have hnat : (a.num.natAbs : Int) = a.num := by omega
      rw [hnat]; exact h2
    · have hnat : (a.num.natAbs : Int) = -a.num := by omega
      rw [hnat, Int.neg_mul]
      rw [Int.neg_mul] at h1
      omega

theorem abs_sq_eqv (a : QRat) : a.abs * a.abs ≈q a * a := by
  change ((a.num.natAbs : Int) * (a.num.natAbs : Int)) * ((a.den * a.den : Nat) : Int) =
         (a.num * a.num) * ((a.den * a.den : Nat) : Int)
  congr 1
  by_cases h : (0 : Int) ≤ a.num
  · have hnat : (a.num.natAbs : Int) = a.num := by omega
    rw [hnat]
  · have hnat : (a.num.natAbs : Int) = -a.num := by omega
    rw [hnat, Int.neg_mul_neg]

theorem mkFrac_eqv_divPos (n : Int) (d : Nat) (hd : 0 < d) :
    mkFrac n d hd ≈q divPos (ofInt n) (ofNat d) (by rw [zero_lt_iff]; change (0 : Int) < (d : Int); omega) := by
  unfold mkFrac divPos invPos ofInt ofNat eqv
  change n * ((1 * d : Nat) : Int) = (n * (1 : Int)) * (d : Int)
  simp

theorem ofNat_add_eqv (m n : Nat) : ofNat (m + n) ≈q ofNat m + ofNat n := by
  change ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * 1 + (n : Int) * 1) * 1
  omega

theorem ofNat_mul_eqv (m n : Nat) : ofNat (m * n) ≈q ofNat m * ofNat n := by
  change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * 1
  simp [Int.natCast_mul]

/-- Exact binomial square identity `(a - b)^2 = a^2 - 2ab + b^2`. -/
theorem sub_sq_eqv (a b : QRat) :
    (a - b) * (a - b) ≈q a * a - (ofNat 2 * a * b) + b * b := by
  have h1 : (a - b) * (a - b) ≈q a * a + a * (-b) + ((-b) * a + (-b) * (-b)) := by
    refine eqv_trans (add_mul_eqv a (-b) (a + (-b))) ?_
    exact eqv_add_congr (mul_add_eqv a a (-b)) (mul_add_eqv (-b) a (-b))
  have hneg1 : (-b) * (-b) ≈q b * b := by
    change ((-b.num) * (-b.num)) * ((b.den * b.den : Nat) : Int) =
           (b.num * b.num) * ((b.den * b.den : Nat) : Int)
    rw [Int.neg_mul_neg]
  have hneg2 : a * (-b) ≈q -(a * b) := by
    change (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
           (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_neg]
  have hneg3 : (-b) * a ≈q -(a * b) :=
    eqv_trans (mul_comm_eqv (-b) a) hneg2
  have htwo : -(a * b) + -(a * b) ≈q -(ofNat 2 * a * b) := by
    change ((-(a.num * b.num)) * ((a.den * b.den : Nat) : Int) +
            (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)) * (((1 * a.den) * b.den : Nat) : Int) =
           (-(2 * a.num * b.num)) * (((a.den * b.den) * (a.den * b.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    have e1 : -(a.num * b.num) * ((a.den : Int) * (b.den : Int)) +
              -(a.num * b.num) * ((a.den : Int) * (b.den : Int)) =
              -(2 * a.num * b.num) * ((a.den : Int) * (b.den : Int)) := by
      have hmul : 2 * a.num * b.num * ((a.den : Int) * (b.den : Int)) =
                  a.num * b.num * ((a.den : Int) * (b.den : Int)) +
                  a.num * b.num * ((a.den : Int) * (b.den : Int)) := by
        rw [Int.mul_assoc 2 a.num b.num, Int.mul_assoc 2 (a.num * b.num)]
        omega
      rw [Int.neg_mul, Int.neg_mul, hmul]
      omega
    rw [e1]; ac_rfl
  refine eqv_trans h1 ?_
  have s1 : a * a + a * (-b) + ((-b) * a + (-b) * (-b)) ≈q
            (a * a + (-(a * b) + -(a * b))) + b * b := by
    refine eqv_trans (eqv_add_congr (eqv_add_congr (eqv_refl _) hneg2) (eqv_add_congr hneg3 hneg1)) ?_
    refine eqv_trans (eqv_symm (add_assoc_eqv (a * a + -(a * b)) (-(a * b)) (b * b))) ?_
    exact eqv_add_congr (add_assoc_eqv (a * a) (-(a * b)) (-(a * b))) (eqv_refl _)
  exact eqv_trans s1 (eqv_add_congr (eqv_add_congr (eqv_refl _) htwo) (eqv_refl _))

/-- Exact AM–GM quadratic inequality `2ab ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : QRat) : ofNat 2 * a * b ≤ a * a + b * b := by
  have hsq : (0 : QRat) ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hexp := sub_sq_eqv a b
  have hge : (0 : QRat) ≤ a * a - ofNat 2 * a * b + b * b :=
    le_trans hsq (le_of_eqv hexp)
  have hrew : a * a - ofNat 2 * a * b + b * b ≈q (a * a + b * b) - ofNat 2 * a * b := by
    change (a * a + -(ofNat 2 * a * b)) + b * b ≈q (a * a + b * b) + -(ofNat 2 * a * b)
    refine eqv_trans (add_assoc_eqv (a * a) (-(ofNat 2 * a * b)) (b * b)) ?_
    refine eqv_trans (eqv_add_congr (eqv_refl _) (add_comm_eqv _ _)) ?_
    exact eqv_symm (add_assoc_eqv _ _ _)
  have hsub : (0 : QRat) ≤ (a * a + b * b) - ofNat 2 * a * b :=
    le_trans hge (le_of_eqv hrew)
  exact (sub_nonneg_iff _ _).mp hsub

end QRat

/-! ## Section 2: Finite Sums over `Fin n`, Cauchy–Schwarz, & Averaging -/

/-- Exact finite sum of `f : Fin n → QRat`. -/
def qsum : {n : Nat} → (Fin n → QRat) → QRat
  | 0, _ => 0
  | n + 1, f => qsum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem qsum_zero {n : Nat} : qsum (fun _ : Fin n => (0 : QRat)) ≈q 0 := by
  induction n with
  | zero => exact QRat.eqv_refl 0
  | succ n ih =>
    simp only [qsum]
    exact QRat.eqv_trans (QRat.eqv_add_congr ih (QRat.eqv_refl 0)) (QRat.add_zero_eqv 0)

theorem qsum_congr {n : Nat} {f g : Fin n → QRat} (h : ∀ i, f i ≈q g i) :
    qsum f ≈q qsum g := by
  induction n with
  | zero => exact QRat.eqv_refl 0
  | succ n ih =>
    simp only [qsum]
    exact QRat.eqv_add_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem qsum_le_qsum {n : Nat} {f g : Fin n → QRat} (h : ∀ i, f i ≤ g i) :
    qsum f ≤ qsum g := by
  induction n with
  | zero => exact QRat.le_refl 0
  | succ n ih =>
    simp only [qsum]
    exact QRat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem qsum_nonneg {n : Nat} {f : Fin n → QRat} (h : ∀ i, (0 : QRat) ≤ f i) :
    (0 : QRat) ≤ qsum f :=
  QRat.le_of_eqv_left (QRat.eqv_symm qsum_zero) (qsum_le_qsum h)

theorem qsum_add {n : Nat} (f g : Fin n → QRat) :
    qsum (fun i => f i + g i) ≈q qsum f + qsum g := by
  induction n with
  | zero => exact QRat.eqv_symm (QRat.add_zero_eqv 0)
  | succ n ih =>
    simp only [qsum]
    have h1 := QRat.eqv_add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc))
      (QRat.eqv_refl (f (Fin.last n) + g (Fin.last n)))
    -- (A + B) + (C + D) ≈ (A + C) + (B + D)
    have hswap (A B C D : QRat) : (A + B) + (C + D) ≈q (A + C) + (B + D) := by
      refine QRat.eqv_trans (QRat.add_assoc_eqv A B (C + D)) ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl A)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv B C D))
          (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv B C) (QRat.eqv_refl D))
            (QRat.add_assoc_eqv C B D)))) ?_
      exact QRat.eqv_symm (QRat.add_assoc_eqv A C (B + D))
    exact QRat.eqv_trans h1 (hswap _ _ _ _)

theorem qsum_sub {n : Nat} (f g : Fin n → QRat) :
    qsum (fun i => f i - g i) ≈q qsum f - qsum g := by
  induction n with
  | zero =>
    show (0 : QRat) ≈q (0 : QRat) + (-(0 : QRat))
    exact QRat.eqv_symm (QRat.add_neg_eqv 0)
  | succ n ih =>
    simp only [qsum]
    have h1 := QRat.eqv_add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc))
      (QRat.eqv_refl (f (Fin.last n) - g (Fin.last n)))
    have hneg_add (B D : QRat) : -(B + D) ≈q -B + -D := by
      change (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * ((B.den * D.den : Nat) : Int) =
             ((-B.num) * (D.den : Int) + (-D.num) * (B.den : Int)) * ((B.den * D.den : Nat) : Int)
      congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
    have hswap (A B C D : QRat) : (A - B) + (C - D) ≈q (A + C) - (B + D) := by
      change (A + -B) + (C + -D) ≈q (A + C) + -(B + D)
      have hs : (A + -B) + (C + -D) ≈q (A + C) + (-B + -D) := by
        refine QRat.eqv_trans (QRat.add_assoc_eqv A (-B) (C + -D)) ?_
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl A)
          (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv (-B) C (-D)))
            (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv (-B) C) (QRat.eqv_refl (-D)))
              (QRat.add_assoc_eqv C (-B) (-D))))) ?_
        exact QRat.eqv_symm (QRat.add_assoc_eqv A C (-B + -D))
      exact QRat.eqv_trans hs (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm (hneg_add B D)))
    exact QRat.eqv_trans h1 (hswap _ _ _ _)

theorem qsum_mul_left {n : Nat} (c : QRat) (f : Fin n → QRat) :
    qsum (fun i => c * f i) ≈q c * qsum f := by
  induction n with
  | zero => exact QRat.eqv_symm (QRat.mul_zero_eqv c)
  | succ n ih =>
    simp only [qsum]
    exact QRat.eqv_trans
      (QRat.eqv_add_congr (ih (fun i => f i.castSucc)) (QRat.eqv_refl _))
      (QRat.eqv_symm (QRat.mul_add_eqv c _ _))

theorem qsum_mul_right {n : Nat} (f : Fin n → QRat) (c : QRat) :
    qsum (fun i => f i * c) ≈q qsum f * c := by
  refine QRat.eqv_trans (qsum_congr (fun i => QRat.mul_comm_eqv (f i) c)) ?_
  exact QRat.eqv_trans (qsum_mul_left c f) (QRat.mul_comm_eqv c (qsum f))

theorem qsum_const {n : Nat} (c : QRat) :
    qsum (fun _ : Fin n => c) ≈q QRat.ofNat n * c := by
  induction n with
  | zero => exact QRat.eqv_symm (QRat.zero_mul_eqv c)
  | succ n ih =>
    simp only [qsum]
    refine QRat.eqv_trans (QRat.eqv_add_congr ih (QRat.eqv_symm (QRat.one_mul_eqv c))) ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv (QRat.ofNat n) 1 c)) ?_
    exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv n 1)) (QRat.eqv_refl c)

theorem qsum_swap {m n : Nat} (f : Fin m → Fin n → QRat) :
    qsum (fun i => qsum (fun j => f i j)) ≈q qsum (fun j => qsum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [qsum]
    exact QRat.eqv_symm qsum_zero
  | succ m ih =>
    simp only [qsum]
    refine QRat.eqv_trans (QRat.eqv_add_congr (ih (fun i j => f i.castSucc j)) (QRat.eqv_refl _)) ?_
    exact QRat.eqv_symm (qsum_add (fun j => qsum (fun i : Fin m => f i.castSucc j)) (fun j => f (Fin.last m) j))

/-- Single-term lower bound for a nonnegative sum. -/
theorem single_le_qsum {n : Nat} {f : Fin n → QRat}
    (hnn : ∀ i, (0 : QRat) ≤ f i) (k : Fin n) : f k ≤ qsum f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [qsum]
    by_cases hlast : k.val = n
    · have hk : k = Fin.last n := Fin.ext hlast
      subst hk
      have h0 := qsum_nonneg (fun i : Fin n => hnn i.castSucc)
      have hadd := QRat.add_le_add h0 (QRat.le_refl (f (Fin.last n)))
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) hadd
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk : k'.castSucc = k := Fin.ext rfl
      have h1 := ih (fun i => hnn i.castSucc) k'
      rw [hk] at h1
      have hadd := QRat.add_le_add h1 (hnn (Fin.last n))
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) hadd

/-- Exact Pigeonhole / Averaging Principle for finite `QRat` sums. -/
theorem qsum_exists_ge_avg {n : Nat} (hn : 0 < n) (f : Fin n → QRat) (c : QRat)
    (h : QRat.ofNat n * c ≤ qsum f) : ∃ i : Fin n, c ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [qsum] at h
      have h1 : c ≤ QRat.ofNat 1 * c := QRat.le_of_eqv (QRat.eqv_symm (QRat.one_mul_eqv c))
      have h2 : (0 : QRat) + f (Fin.last 0) ≤ f (Fin.last 0) :=
        QRat.le_of_eqv (QRat.zero_add_eqv _)
      exact QRat.le_trans h1 (QRat.le_trans h h2)
    | succ m =>
      by_cases hlast : c ≤ f (Fin.last (m + 1))
      · exact ⟨Fin.last (m + 1), hlast⟩
      · have hlt : f (Fin.last (m + 1)) ≤ c := by
          rcases QRat.le_total c (f (Fin.last (m + 1))) with hge | hle
          · exact absurd hge hlast
          · exact hle
        simp only [qsum] at h
        have hstep : QRat.ofNat (m + 1) * c + c ≤ qsum (fun i : Fin (m + 1) => f i.castSucc) + c := by
          have hl : QRat.ofNat (m + 1) * c + c ≈q QRat.ofNat (m + 2) * c := by
            refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm (QRat.one_mul_eqv c))) ?_
            refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv _ _ _)) ?_
            exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv (m + 1) 1)) (QRat.eqv_refl c)
          have hr : qsum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) ≤
                    qsum (fun i : Fin (m + 1) => f i.castSucc) + c :=
            QRat.add_le_add (QRat.le_refl _) hlt
          exact QRat.le_trans (QRat.le_of_eqv hl) (QRat.le_trans h hr)
        -- Cancel `+ c` on both sides via `+ (-c)`!
        have hsub : QRat.ofNat (m + 1) * c ≤ qsum (fun i : Fin (m + 1) => f i.castSucc) := by
          have h2 := QRat.add_le_add hstep (QRat.le_refl (-c))
          have hl : QRat.ofNat (m + 1) * c ≈q (QRat.ofNat (m + 1) * c + c) + (-c) := by
            refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_zero_eqv _)) ?_
            refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm (QRat.add_neg_eqv c))) ?_
            exact QRat.eqv_symm (QRat.add_assoc_eqv _ _ _)
          have hr : (qsum (fun i : Fin (m + 1) => f i.castSucc) + c) + (-c) ≈q
                    qsum (fun i : Fin (m + 1) => f i.castSucc) := by
            refine QRat.eqv_trans (QRat.add_assoc_eqv _ _ _) ?_
            refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_neg_eqv c)) ?_
            exact QRat.add_zero_eqv _
          exact QRat.le_trans (QRat.le_of_eqv hl) (QRat.le_trans h2 (QRat.le_of_eqv hr))
        rcases ih (by omega) (fun i => f i.castSucc) hsub with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩

/-- Exact Lagrange / Cauchy–Schwarz identity in `QRat`:
    `(∑ a_i b_i)^2 ≤ (∑ a_i^2) * (∑ b_i^2)`. -/
theorem qsum_cauchy_schwarz {n : Nat} (a b : Fin n → QRat) :
    qsum (fun i => a i * b i) * qsum (fun i => a i * b i) ≤
    qsum (fun i => a i * a i) * qsum (fun i => b i * b i) := by
  -- Proof via 0 ≤ ∑_i ∑_j (a_i b_j - a_j b_i)^2 = 2 (∑ a_i^2)(∑ b_j^2) - 2 (∑ a_i b_i)^2!
  have hnn : (0 : QRat) ≤
      qsum (fun i => qsum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    qsum_nonneg (fun i => qsum_nonneg (fun j => QRat.sq_nonneg _))
  -- Expand each inner square: (a_i b_j)^2 - 2 a_i b_i a_j b_j + (a_j b_i)^2
  have hexp_term (i j : Fin n) :
      (a i * b j - a j * b i) * (a i * b j - a j * b i) ≈q
      ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
      (QRat.ofNat 2 * (a i * b i) * (a j * b j)) := by
    refine QRat.eqv_trans (QRat.sub_sq_eqv (a i * b j) (a j * b i)) ?_
    have t1 : (a i * b j) * (a i * b j) ≈q (a i * a i) * (b j * b j) := by
      unfold QRat.eqv; change ((a i).num * (b j).num * ((a i).num * (b j).num)) *
        ((((a i).den * (a i).den) * ((b j).den * (b j).den) : Nat) : Int) =
        (((a i).num * (a i).num) * ((b j).num * (b j).num)) *
        ((((a i).den * (b j).den) * ((a i).den * (b j).den) : Nat) : Int)
      simp only [Int.natCast_mul]; ac_rfl
    have t2 : (a j * b i) * (a j * b i) ≈q (a j * a j) * (b i * b i) := by
      unfold QRat.eqv; change ((a j).num * (b i).num * ((a j).num * (b i).num)) *
        ((((a j).den * (a j).den) * ((b i).den * (b i).den) : Nat) : Int) =
        (((a j).num * (a j).num) * ((b i).num * (b i).num)) *
        ((((a j).den * (b i).den) * ((a j).den * (b i).den) : Nat) : Int)
      simp only [Int.natCast_mul]; ac_rfl
    have t3 : QRat.ofNat 2 * (a i * b j) * (a j * b i) ≈q QRat.ofNat 2 * (a i * b i) * (a j * b j) := by
      unfold QRat.eqv
      change (2 * ((a i).num * (b j).num) * ((a j).num * (b i).num)) *
        (((1 * ((a i).den * (b i).den)) * ((a j).den * (b j).den) : Nat) : Int) =
        (2 * ((a i).num * (b i).num) * ((a j).num * (b j).num)) *
        (((1 * ((a i).den * (b j).den)) * ((a j).den * (b i).den) : Nat) : Int)
      simp only [Int.natCast_mul]; ac_rfl
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_sub_congr t1 t3) t2) ?_
    change ((a i * a i) * (b j * b j) + -(QRat.ofNat 2 * (a i * b i) * (a j * b j))) +
           (a j * a j) * (b i * b i) ≈q
           ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) +
           -(QRat.ofNat 2 * (a i * b i) * (a j * b j))
    refine QRat.eqv_trans (QRat.add_assoc_eqv _ _ _) ?_
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_comm_eqv _ _)) ?_
    exact QRat.eqv_symm (QRat.add_assoc_eqv _ _ _)
  let SA := qsum (fun i => a i * a i)
  let SB := qsum (fun i => b i * b i)
  let SAB := qsum (fun i => a i * b i)
  have hsum_eqv :
      qsum (fun i => qsum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) ≈q
      (SA * SB + SA * SB) - (QRat.ofNat 2 * SAB * SAB) := by
    refine QRat.eqv_trans (qsum_congr (fun i => qsum_congr (fun j => hexp_term i j))) ?_
    refine QRat.eqv_trans (qsum_congr (fun i => qsum_sub _ _)) ?_
    refine QRat.eqv_trans (qsum_sub _ _) ?_
    refine QRat.eqv_sub_congr ?_ ?_
    · refine QRat.eqv_trans (qsum_congr (fun i => qsum_add _ _)) ?_
      refine QRat.eqv_trans (qsum_add _ _) ?_
      refine QRat.eqv_add_congr ?_ ?_
      · refine QRat.eqv_trans (qsum_congr (fun i => qsum_mul_left (a i * a i) (fun j => b j * b j))) ?_
        exact qsum_mul_right (fun i => a i * a i) SB
      · refine QRat.eqv_trans (qsum_swap (fun i j => (a j * a j) * (b i * b i))) ?_
        refine QRat.eqv_trans (qsum_congr (fun j => qsum_mul_left (a j * a j) (fun i => b i * b i))) ?_
        exact qsum_mul_right (fun j => a j * a j) SB
    · refine QRat.eqv_trans (qsum_congr (fun i => qsum_mul_left (QRat.ofNat 2 * (a i * b i)) (fun j => a j * b j))) ?_
      refine QRat.eqv_trans (qsum_mul_right (fun i => QRat.ofNat 2 * (a i * b i)) SAB) ?_
      exact QRat.eqv_mul_congr (qsum_mul_left (QRat.ofNat 2) (fun i => a i * b i)) (QRat.eqv_refl SAB)
  have hge : (0 : QRat) ≤ (SA * SB + SA * SB) - (QRat.ofNat 2 * SAB * SAB) :=
    QRat.le_trans hnn (QRat.le_of_eqv hsum_eqv)
  have h2le : QRat.ofNat 2 * SAB * SAB ≤ SA * SB + SA * SB :=
    (QRat.sub_nonneg_iff _ _).mp hge
  have h2eq_l : QRat.ofNat 2 * (SAB * SAB) ≈q QRat.ofNat 2 * SAB * SAB :=
    QRat.eqv_symm (QRat.mul_assoc_eqv (QRat.ofNat 2) SAB SAB)
  have h2eq_r : SA * SB + SA * SB ≈q QRat.ofNat 2 * (SA * SB) := by
    have h1 := QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv (SA * SB)))
      (QRat.eqv_symm (QRat.one_mul_eqv (SA * SB)))
    refine QRat.eqv_trans h1 ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 (SA * SB))) ?_
    exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)
  have h2mul : QRat.ofNat 2 * (SAB * SAB) ≤ QRat.ofNat 2 * (SA * SB) :=
    QRat.le_trans (QRat.le_of_eqv h2eq_l) (QRat.le_trans h2le (QRat.le_of_eqv h2eq_r))
  -- Cancel factor of 2 > 0
  have h2pos : (0 : QRat) < QRat.ofNat 2 := by rw [QRat.zero_lt_iff]; decide
  have hinv := QRat.invPos_pos (QRat.ofNat 2) h2pos
  have hmul_inv := QRat.mul_le_mul_of_nonneg_left (QRat.le_of_lt hinv) h2mul
  have hl_id : QRat.invPos (QRat.ofNat 2) h2pos * (QRat.ofNat 2 * (SAB * SAB)) ≈q SAB * SAB :=
    QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.invPos_mul_eqv _ h2pos) (QRat.eqv_refl _))
        (QRat.one_mul_eqv _))
  have hr_id : QRat.invPos (QRat.ofNat 2) h2pos * (QRat.ofNat 2 * (SA * SB)) ≈q SA * SB :=
    QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.invPos_mul_eqv _ h2pos) (QRat.eqv_refl _))
        (QRat.one_mul_eqv _))
  exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm hl_id))
    (QRat.le_trans hmul_inv (QRat.le_of_eqv hr_id))

/-- Special case `b = 1` of Cauchy–Schwarz: `(∑ a_i)^2 ≤ n * ∑ a_i^2`. -/
theorem qsum_sq_le_card_mul_qsum_sq {n : Nat} (a : Fin n → QRat) :
    qsum a * qsum a ≤ QRat.ofNat n * qsum (fun i => a i * a i) := by
  have hcs := qsum_cauchy_schwarz a (fun _ => (1 : QRat))
  have hl : qsum a ≈q qsum (fun i => a i * 1) :=
    qsum_congr (fun i => QRat.eqv_symm (QRat.mul_one_eqv (a i)))
  have hr : qsum (fun _ : Fin n => (1 : QRat) * 1) ≈q QRat.ofNat n := by
    refine QRat.eqv_trans (qsum_congr (fun _ => QRat.mul_one_eqv 1)) ?_
    exact QRat.eqv_trans (qsum_const (1 : QRat)) (QRat.mul_one_eqv _)
  have hL : qsum a * qsum a ≤ qsum (fun i => a i * 1) * qsum (fun i => a i * 1) :=
    QRat.le_of_eqv (QRat.eqv_mul_congr hl hl)
  have hR : qsum (fun i => a i * a i) * qsum (fun _ : Fin n => (1 : QRat) * 1) ≤
            QRat.ofNat n * qsum (fun i => a i * a i) :=
    QRat.le_of_eqv (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hr) (QRat.mul_comm_eqv _ _))
  exact QRat.le_trans hL (QRat.le_trans hcs hR)

/-! ## Section 3: Exact Gaussian Rationals (`QGauss = ℚ[i]`) -/

/-- Exact Gaussian rational `re + im · i` over `QRat`. -/
structure QGauss where
  re : QRat
  im : QRat

namespace QGauss

def zero : QGauss := ⟨0, 0⟩
def one : QGauss := ⟨1, 0⟩
def imagI : QGauss := ⟨0, 1⟩
def ofQRat (q : QRat) : QGauss := ⟨q, 0⟩

def add (z w : QGauss) : QGauss := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : QGauss) : QGauss := ⟨-z.re, -z.im⟩
def sub (z w : QGauss) : QGauss := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : QGauss) : QGauss := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QGauss) : QGauss := ⟨z.re, -z.im⟩
def normSq (z : QGauss) : QRat := z.re * z.re + z.im * z.im
def smul (c : QRat) (z : QGauss) : QGauss := ⟨c * z.re, c * z.im⟩

def eqv (z w : QGauss) : Prop := (z.re ≈q w.re) ∧ (z.im ≈q w.im)

instance : Add QGauss := ⟨add⟩
instance : Neg QGauss := ⟨neg⟩
instance : Sub QGauss := ⟨sub⟩
instance : Mul QGauss := ⟨mul⟩
infix:50 " ≈g " => eqv

def pow (z : QGauss) : Nat → QGauss
  | 0 => one
  | k + 1 => mul (pow z k) z

theorem normSq_nonneg (z : QGauss) : (0 : QRat) ≤ z.normSq := by
  unfold normSq
  have h := QRat.add_le_add (QRat.sq_nonneg z.re) (QRat.sq_nonneg z.im)
  exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv 0)) h

theorem normSq_conj (z : QGauss) : z.conj.normSq ≈q z.normSq := by
  unfold normSq conj
  refine QRat.eqv_add_congr (QRat.eqv_refl _) ?_
  change ((-z.im.num) * (-z.im.num)) * ((z.im.den * z.im.den : Nat) : Int) =
         (z.im.num * z.im.num) * ((z.im.den * z.im.den : Nat) : Int)
  rw [Int.neg_mul_neg]

theorem normSq_congr {z w : QGauss} (h : z ≈g w) : z.normSq ≈q w.normSq :=
  QRat.eqv_add_congr (QRat.eqv_mul_congr h.1 h.1) (QRat.eqv_mul_congr h.2 h.2)

/-- Exact Brahmagupta–Fibonacci multiplicative identity `|z w|^2 = |z|^2 |w|^2`. -/
theorem normSq_mul (z w : QGauss) : (z * w).normSq ≈q z.normSq * w.normSq := by
  -- Prove directly by expanding in integers!
  let a := z.re.num; let da : Int := z.re.den
  let b := z.im.num; let db : Int := z.im.den
  let c := w.re.num; let dc : Int := w.re.den
  let d := w.im.num; let dd : Int := w.im.den
  change
    ((a * c * (db * dd) + -(b * d) * (da * dc)) * (a * c * (db * dd) + -(b * d) * (da * dc)) *
      (((da * dd * (db * dc)) * (da * dd * (db * dc)) : Int)) +
     (a * d * (db * dc) + b * c * (da * dd)) * (a * d * (db * dc) + b * c * (da * dd)) *
      (((da * dc * (db * dd)) * (da * dc * (db * dd)) : Int))) *
      (((da * da * (db * db)) * (dc * dc * (dd * dd)) : Int)) =
    ((a * a * (db * db) + b * b * (da * da)) * (c * c * (dd * dd) + d * d * (dc * dc))) *
      ((((da * dc * (db * dd)) * (da * dc * (db * dd))) *
        ((da * dd * (db * dc)) * (da * dd * (db * dc))) : Int))
  -- Factor out common denominator square `S = (da*db*dc*dd)^2`!
  -- Let A = a*db, B = b*da, C = c*dd, D = d*dc:
  -- Notice: a*c*(db*dd) - b*d*(da*dc) = A*C - B*D,
  --         a*d*(db*dc) + b*c*(da*dd) = A*D + B*C,
  --         a*a*db^2 + b*b*da^2 = A^2 + B^2,
  --         c*c*dd^2 + d*d*dc^2 = C^2 + D^2!
  have h1 : a * c * (db * dd) + -(b * d) * (da * dc) = (a * db) * (c * dd) - (b * da) * (d * dc) := by
    rw [Int.neg_mul]; have e1 : a * c * (db * dd) = (a * db) * (c * dd) := by ac_rfl
    have e2 : b * d * (da * dc) = (b * da) * (d * dc) := by ac_rfl
    rw [e1, e2]; omega
  have h2 : a * d * (db * dc) + b * c * (da * dd) = (a * db) * (d * dc) + (b * da) * (c * dd) := by
    have e1 : a * d * (db * dc) = (a * db) * (d * dc) := by ac_rfl
    have e2 : b * c * (da * dd) = (b * da) * (c * dd) := by ac_rfl
    rw [e1, e2]
  have h3 : a * a * (db * db) + b * b * (da * da) = (a * db) * (a * db) + (b * da) * (b * da) := by
    have e1 : a * a * (db * db) = (a * db) * (a * db) := by ac_rfl
    have e2 : b * b * (da * da) = (b * da) * (b * da) := by ac_rfl
    rw [e1, e2]
  have h4 : c * c * (dd * dd) + d * d * (dc * dc) = (c * dd) * (c * dd) + (d * dc) * (d * dc) := by
    have e1 : c * c * (dd * dd) = (c * dd) * (c * dd) := by ac_rfl
    have e2 : d * d * (dc * dc) = (d * dc) * (d * dc) := by ac_rfl
    rw [e1, e2]
  have hd1 : da * dd * (db * dc) * (da * dd * (db * dc)) =
             da * da * (db * db) * (dc * dc * (dd * dd)) := by ac_rfl
  have hd2 : da * dc * (db * dd) * (da * dc * (db * dd)) =
             da * da * (db * db) * (dc * dc * (dd * dd)) := by ac_rfl
  rw [h1, h2, h3, h4, hd1, hd2]
  generalize a * db = A; generalize b * da = B; generalize c * dd = C; generalize d * dc = D
  generalize da * da * (db * db) * (dc * dc * (dd * dd)) = S
  have hbf : (A * C - B * D) * (A * C - B * D) + (A * D + B * C) * (A * D + B * C) =
             (A * A + B * B) * (C * C + D * D) := by
    have l1 : (A * C - B * D) * (A * C - B * D) =
              A * C * (A * C) - A * C * (B * D) - B * D * (A * C) + B * D * (B * D) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have l2 : (A * D + B * C) * (A * D + B * C) =
              A * D * (A * D) + A * D * (B * C) + B * C * (A * D) + B * C * (B * C) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have r1 : (A * A + B * B) * (C * C + D * D) =
              A * A * (C * C) + A * A * (D * D) + B * B * (C * C) + B * B * (D * D) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have c1 : A * C * (A * C) = A * A * (C * C) := by ac_rfl
    have c2 : B * D * (B * D) = B * B * (D * D) := by ac_rfl
    have c3 : A * D * (A * D) = A * A * (D * D) := by ac_rfl
    have c4 : B * C * (B * C) = B * B * (C * C) := by ac_rfl
    have c5 : A * C * (B * D) = A * D * (B * C) := by ac_rfl
    have c6 : B * D * (A * C) = B * C * (A * D) := by ac_rfl
    rw [l1, l2, r1, c1, c2, c3, c4, c5, c6]; omega
  rw [← Int.add_mul, hbf]; ac_rfl

/-- Exact parallelogram inequality `|z + w|^2 ≤ 2|z|^2 + 2|w|^2`. -/
theorem normSq_add_le (z w : QGauss) :
    (z + w).normSq ≤ QRat.ofNat 2 * z.normSq + QRat.ofNat 2 * w.normSq := by
  have hsq (x y : QRat) : (x + y) * (x + y) ≤ QRat.ofNat 2 * (x * x) + QRat.ofNat 2 * (y * y) := by
    have hnn : (0 : QRat) ≤ (x - y) * (x - y) := QRat.sq_nonneg (x - y)
    have hsum : (x + y) * (x + y) + (x - y) * (x - y) ≈q
                QRat.ofNat 2 * (x * x) + QRat.ofNat 2 * (y * y) := by
      have hp : (x + y) * (x + y) ≈q x * x + QRat.ofNat 2 * x * y + y * y := by
        have h1 := QRat.eqv_trans (QRat.add_mul_eqv x y (x + y))
          (QRat.eqv_add_congr (QRat.mul_add_eqv x x y) (QRat.mul_add_eqv y x y))
        have ht : x * y + y * x ≈q QRat.ofNat 2 * x * y := by
          have hc := QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv (x * y)))
            (QRat.eqv_trans (QRat.mul_comm_eqv y x) (QRat.eqv_symm (QRat.one_mul_eqv (x * y))))
          refine QRat.eqv_trans hc ?_
          refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 (x * y))) ?_
          refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)) ?_
          exact QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)
        refine QRat.eqv_trans h1 ?_
        refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv (x * x + x * y) (y * x) (y * y))) ?_
        exact QRat.eqv_add_congr
          (QRat.eqv_trans (QRat.add_assoc_eqv (x * x) (x * y) (y * x))
            (QRat.eqv_add_congr (QRat.eqv_refl _) ht)) (QRat.eqv_refl _)
      have hm := QRat.sub_sq_eqv x y
      -- Sum hp and hm directly in Int!
      have htot := QRat.eqv_add_congr hp hm
      refine QRat.eqv_trans htot ?_
      have hx2 : x * x + x * x ≈q QRat.ofNat 2 * (x * x) := by
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv _))
          (QRat.eqv_symm (QRat.one_mul_eqv _))) ?_
        refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 _)) ?_
        exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)
      have hy2 : y * y + y * y ≈q QRat.ofNat 2 * (y * y) := by
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv _))
          (QRat.eqv_symm (QRat.one_mul_eqv _))) ?_
        refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 _)) ?_
        exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)
      -- Cancel `+ 2xy` and `- 2xy`
      have hcanc (X Y Z : QRat) : (X + Z + Y) + (X + -Z + Y) ≈q (X + X) + (Y + Y) := by
        have hstep1 : (X + Z + Y) + (X + -Z + Y) ≈q ((X + Z) + (X + -Z)) + (Y + Y) := by
          refine QRat.eqv_trans (QRat.add_assoc_eqv (X + Z) Y (X + -Z + Y)) ?_
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _)
            (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv Y (X + -Z) Y))
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv Y (X + -Z)) (QRat.eqv_refl Y))
                (QRat.add_assoc_eqv (X + -Z) Y Y)))) ?_
          exact QRat.eqv_symm (QRat.add_assoc_eqv (X + Z) (X + -Z) (Y + Y))
        have hstep2 : (X + Z) + (X + -Z) ≈q X + X := by
          refine QRat.eqv_trans (QRat.add_assoc_eqv X Z (X + -Z)) ?_
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl X)
            (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv Z X (-Z)))
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv Z X) (QRat.eqv_refl (-Z)))
                (QRat.eqv_trans (QRat.add_assoc_eqv X Z (-Z))
                  (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl X) (QRat.add_neg_eqv Z))
                    (QRat.add_zero_eqv X)))))) (QRat.eqv_refl _)
        exact QRat.eqv_trans hstep1 (QRat.eqv_add_congr hstep2 (QRat.eqv_refl _))
      exact QRat.eqv_trans (hcanc (x * x) (y * y) (QRat.ofNat 2 * x * y)) (QRat.eqv_add_congr hx2 hy2)
    have hadd := QRat.add_le_add (QRat.le_refl ((x + y) * (x + y))) hnn
    exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm (QRat.add_zero_eqv _)))
      (QRat.le_trans hadd (QRat.le_of_eqv hsum))
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤
         QRat.ofNat 2 * (z.re * z.re + z.im * z.im) + QRat.ofNat 2 * (w.re * w.re + w.im * w.im)
  have h1 := hsq z.re w.re
  have h2 := hsq z.im w.im
  have hcomb := QRat.add_le_add h1 h2
  have hr : (QRat.ofNat 2 * (z.re * z.re) + QRat.ofNat 2 * (w.re * w.re)) +
            (QRat.ofNat 2 * (z.im * z.im) + QRat.ofNat 2 * (w.im * w.im)) ≈q
            QRat.ofNat 2 * (z.re * z.re + z.im * z.im) +
            QRat.ofNat 2 * (w.re * w.re + w.im * w.im) := by
    have hswap (A B C D : QRat) : (A + B) + (C + D) ≈q (A + C) + (B + D) := by
      refine QRat.eqv_trans (QRat.add_assoc_eqv A B (C + D)) ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl A)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv B C D))
          (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv B C) (QRat.eqv_refl D))
            (QRat.add_assoc_eqv C B D)))) ?_
      exact QRat.eqv_symm (QRat.add_assoc_eqv A C (B + D))
    exact QRat.eqv_trans (hswap _ _ _ _)
      (QRat.eqv_add_congr (QRat.eqv_symm (QRat.mul_add_eqv _ _ _))
        (QRat.eqv_symm (QRat.mul_add_eqv _ _ _)))
  exact QRat.le_trans hcomb (QRat.le_of_eqv hr)

/-- Exact finite sum in `QGauss`. -/
def gsum : {n : Nat} → (Fin n → QGauss) → QGauss
  | 0, _ => zero
  | n + 1, f => gsum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem gsum_re {n : Nat} (f : Fin n → QGauss) : (gsum f).re = qsum (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gsum, qsum, HAdd.hAdd, Add.add, add]; rw [ih]

theorem gsum_im {n : Nat} (f : Fin n → QGauss) : (gsum f).im = qsum (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gsum, qsum, HAdd.hAdd, Add.add, add]; rw [ih]

/-- Exact Cauchy–Schwarz norm bound `|∑_{i < n} z_i|^2 ≤ n · ∑_{i < n} |z_i|^2`. -/
theorem normSq_gsum_le {n : Nat} (f : Fin n → QGauss) :
    (gsum f).normSq ≤ QRat.ofNat n * qsum (fun i => (f i).normSq) := by
  unfold normSq
  rw [gsum_re, gsum_im]
  have h1 := qsum_sq_le_card_mul_qsum_sq (fun i => (f i).re)
  have h2 := qsum_sq_le_card_mul_qsum_sq (fun i => (f i).im)
  have hadd := QRat.add_le_add h1 h2
  have hr : QRat.ofNat n * qsum (fun i => (f i).re * (f i).re) +
            QRat.ofNat n * qsum (fun i => (f i).im * (f i).im) ≈q
            QRat.ofNat n * qsum (fun i => (f i).re * (f i).re + (f i).im * (f i).im) :=
    QRat.eqv_trans (QRat.eqv_symm (QRat.mul_add_eqv _ _ _))
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (qsum_add _ _)))
  exact QRat.le_trans hadd (QRat.le_of_eqv hr)

end QGauss

/-! ## Section 4: Constructive Rational Square Root Approximation (Zero `Real`) -/

/-- Exact integer square root `isqrt n` satisfying `isqrt n ^ 2 ≤ n < (isqrt n + 1) ^ 2`. -/
def isqrtAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let r := isqrtAux n k
    if (r + 1) * (r + 1) ≤ n then r + 1 else r

theorem isqrtAux_le (n k : Nat) : isqrtAux n k * isqrtAux n k ≤ n := by
  induction k with
  | zero => simp [isqrtAux]
  | succ k ih =>
    simp only [isqrtAux]
    split
    · assumption
    · exact ih

theorem isqrtAux_upper (n k : Nat) (hk : n < (isqrtAux n k + 1) * (isqrtAux n k + 1) ∨ isqrtAux n k = k) :
    n < (isqrtAux n (k + 1) + 1) * (isqrtAux n (k + 1) + 1) ∨ isqrtAux n (k + 1) = k + 1 := by
  simp only [isqrtAux]
  split
  · next hle =>
    rcases hk with hlt | heq
    · exfalso; omega
    · right; omega
  · next hgt =>
    left; omega

theorem isqrtAux_exact (n k : Nat) (hk : n < (k + 1) * (k + 1)) :
    isqrtAux n k * isqrtAux n k ≤ n ∧ n < (isqrtAux n k + 1) * (isqrtAux n k + 1) := by
  refine ⟨isqrtAux_le n k, ?_⟩
  have hinv : ∀ m, n < (isqrtAux n m + 1) * (isqrtAux n m + 1) ∨ isqrtAux n m = m := by
    intro m
    induction m with
    | zero => right; rfl
    | succ m ih => exact isqrtAux_upper n m ih
  rcases hinv k with hlt | heq
  · exact hlt
  · rw [heq]; exact hk

/-- Constructive rational square root approximation: for any `q ≥ 0` and precision `K ≥ 1`,
    produces `s ≥ 0` with `s^2 ≤ q` and `q - s^2 ≤ (2 s + 1) / K`, and in particular
    for `q ≤ B` produces `0 ≤ q - s^2 ≤ 1 / M` cleanly via integer `isqrt`! -/
theorem exists_qrat_sqrt_approx (q : QRat) (hq : (0 : QRat) ≤ q) (M : Nat) (hM : 0 < M) :
    ∃ s : QRat, (0 : QRat) ≤ s ∧ s * s ≤ q ∧ q - s * s ≤ QRat.mkFrac 1 M hM := by
  rw [QRat.zero_le_iff] at hq
  -- Choose scale `L = 2 * M * (q.num.natAbs + q.den + 1)` so `(2 s + 1) / L ≤ 1 / M`!
  let a : Nat := q.num.natAbs
  have ha : (a : Int) = q.num := by omega
  let L : Nat := 2 * M * (a + q.den + 1)
  have hL : 0 < L := by
    dsimp only [L]
    have h1 : 0 < 2 * M := by omega
    have h2 : 0 < a + q.den + 1 := by omega
    exact Nat.mul_pos h1 h2
  -- Target integer `T = a * L * L / q.den`, take `r = isqrt(T)` with `k = a * L + L`!
  let T : Nat := (a * L * L) / q.den
  let bound : Nat := a * L + L
  have hTlt : T < (bound + 1) * (bound + 1) := by
    have hdiv : T ≤ a * L * L := Nat.div_le_self _ _
    have h1 : a * L * L ≤ (a * L + L) * (a * L + L) := by
      have haL : a * L ≤ a * L + L := Nat.le_add_right _ _
      have hLle : L ≤ a * L + L := Nat.le_add_left _ _
      exact Nat.mul_le_mul haL hLle
    have h2 : (a * L + L) * (a * L + L) < (a * L + L + 1) * (a * L + L + 1) := by
      have : (a * L + L) < a * L + L + 1 := Nat.lt_succ_self _
      exact Nat.mul_lt_mul_of_lt_of_lt this this
    exact Nat.lt_of_le_of_lt (Nat.le_trans hdiv h1) h2
  let r : Nat := isqrtAux T bound
  have hr := isqrtAux_exact T bound hTlt
  let s : QRat := QRat.mkFrac (r : Int) L hL
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [QRat.zero_le_iff]; exact Int.natCast_nonneg r
  · -- `s * s ≤ q` <=> `r^2 * q.den ≤ a * L^2`
    change ((r : Int) * (r : Int)) * (q.den : Int) ≤ q.num * ((L * L : Nat) : Int)
    rw [← ha]
    have h1 : r * r ≤ T := hr.1
    have h2 : T * q.den ≤ a * L * L := Nat.div_mul_le_self _ _
    have h3 : r * r * q.den ≤ a * L * L := Nat.le_trans (Nat.mul_le_mul_right q.den h1) h2
    have h4 : r * r * q.den ≤ a * (L * L) := by rw [← Nat.mul_assoc]; exact h3
    exact_mod_cast h4
  · -- `q - s * s ≤ 1 / M` <=> `M * (a * L^2 - r^2 * q.den) ≤ q.den * L^2`
    change (q.num * ((L * L : Nat) : Int) + (-((r : Int) * (r : Int))) * (q.den : Int)) * (M : Int) ≤
           (1 : Int) * ((q.den * (L * L) : Nat) : Int)
    rw [← ha, Int.neg_mul]
    -- Since `(r+1)^2 > T`, we have `a * L^2 < (T + 1) * q.den ≤ (r + 1)^2 * q.den`!
    -- Wait: `a * L^2 < (r + 1)^2 * q.den` => `a * L^2 - r^2 * q.den ≤ (2*r + 1) * q.den`!
    have hlt1 : a * L * L < (T + 1) * q.den := by
      have hmod := Nat.div_add_mod (a * L * L) q.den
      have hrm : (a * L * L) % q.den < q.den := Nat.mod_lt _ q.den_pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q.den T] at *
      omega
    have hle2 : T + 1 ≤ (r + 1) * (r + 1) := hr.2
    have hlt3 : a * L * L < (r + 1) * (r + 1) * q.den :=
      Nat.lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right q.den hle2)
    -- Bound `r ≤ (a + 1) * L`? Even better: `r^2 ≤ a * L^2` and `a ≤ (a + q.den)` so `r ≤ (a + q.den) * L`!
    have hr_le : r ≤ (a + q.den) * L := by
      by_cases hgt : (a + q.den) * L < r
      · exfalso
        have hsq1 : ((a + q.den) * L) * ((a + q.den) * L) < r * r :=
          Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        have hsq2 : r * r ≤ a * L * L := Nat.le_trans hr.1 (Nat.div_le_self _ _)
        have hsq3 : a * L * L ≤ ((a + q.den) * L) * ((a + q.den) * L) := by
          have h1 : a ≤ a + q.den := Nat.le_add_right a q.den
          have h2 : 1 ≤ a + q.den := by have := q.den_pos; omega
          have h3 : a * L ≤ (a + q.den) * L := Nat.mul_le_mul_right L h1
          have h4 : L ≤ (a + q.den) * L := by
            simpa [Nat.one_mul] using Nat.mul_le_mul_right L h2
          exact Nat.mul_le_mul h3 h4
        omega
      · omega
    -- Therefore `(2 * r + 1) * M ≤ L`? Check:
    -- `2 * r + 1 ≤ 2 * (a + q.den) * L + 1 < 2 * (a + q.den + 1) * L`?
    -- Wait: we need `(2 * r + 1) * M ≤ L * L`!
    -- Check! `(2 * r + 1) * M ≤ (2 * (a + q.den) * L + 1) * M ≤ 2 * (a + q.den + 1) * M * L = L * L`!!
    have hkey : (2 * r + 1) * M ≤ L * L := by
      have h1 : 2 * r + 1 ≤ 2 * (a + q.den) * L + L := by
        have h1L : 1 ≤ L := hL
        have h2r : 2 * r ≤ 2 * ((a + q.den) * L) := Nat.mul_le_mul_left 2 hr_le
        rw [← Nat.mul_assoc] at h2r
        omega
      have h2 : 2 * (a + q.den) * L + L ≤ 2 * (a + q.den + 1) * L := by
        have : 2 * (a + q.den + 1) = 2 * (a + q.den) + 2 := by omega
        rw [this, Nat.add_mul]
        omega
      have h3 : (2 * r + 1) * M ≤ (2 * (a + q.den + 1) * L) * M :=
        Nat.mul_le_mul_right M (Nat.le_trans h1 h2)
      have h4 : (2 * (a + q.den + 1) * L) * M = L * L := by
        dsimp only [L]; ac_rfl
      rw [h4] at h3
      exact h3
    -- Now combine `a * (L * L) ≤ r * r * q.den + (2 * r + 1) * q.den`!
    have hdiff_nat : a * (L * L) ≤ r * r * q.den + (2 * r + 1) * q.den := by
      have hexp : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hexp, Nat.add_mul] at hlt3
      rw [← Nat.mul_assoc]
      exact Nat.le_of_lt hlt3
    have hmul_M : (a * (L * L) - r * r * q.den) * M ≤ q.den * (L * L) := by
      have h1 : a * (L * L) - r * r * q.den ≤ (2 * r + 1) * q.den := by omega
      have h2 : (a * (L * L) - r * r * q.den) * M ≤ (2 * r + 1) * q.den * M :=
        Nat.mul_le_mul_right M h1
      have h3 : (2 * r + 1) * q.den * M = q.den * ((2 * r + 1) * M) := by ac_rfl
      rw [h3] at h2
      exact Nat.le_trans h2 (Nat.mul_le_mul_left q.den hkey)
    have hle_rr : r * r * q.den ≤ a * (L * L) := by
      have h1 := Nat.mul_le_mul_right q.den hr.1
      have h2 := Nat.div_mul_le_self (a * L * L) q.den
      rw [← Nat.mul_assoc]
      exact Nat.le_trans h1 h2
    -- Cast to `Int` cleanly
    have hcast : (((a * (L * L) : Nat) : Int) - ((r * r * q.den : Nat) : Int)) * (M : Int) ≤
                 ((q.den * (L * L) : Nat) : Int) := by
      have hsub_cast : ((a * (L * L) - r * r * q.den : Nat) : Int) =
                       ((a * (L * L) : Nat) : Int) - ((r * r * q.den : Nat) : Int) :=
        Int.ofNat_sub hle_rr
      rw [← hsub_cast]
      exact_mod_cast hmul_M
    simp only [Int.natCast_mul, Int.one_mul] at hcast ⊢
    rw [Int.sub_eq_add_neg] at hcast
    exact hcast

end UncondCrowns

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Pillar 3 (Target F01 / M01 — Two-Sided Quantitative Sandwich on r_3(N)):
Zero-Mathlib, zero-Real, zero-Complex, zero-Float machine-checked proofs of:
  1. Behrend's 1946 Sub-Exponential Lower Bound (`behrend_1946_lower_bound`):
       ∀ N ≥ 16, ∃ A : Fin N → Bool, Is3APFreeNat A ∧
         N ≤ natCount A * (2 ^ (4 * Nat.sqrt (Nat.log2 N) + 3) * Nat.sqrt (Nat.log2 N))
  2. Exact Stereographic Unit-Circle 2^m-th Roots of Unity in `QGauss = ℚ[i]`
     (`exists_qgauss_root_2pow`), with exact unit norm `|ω^k|^2 = 1`, zero radial drift,
     exact `QGauss` Lagrange/Cauchy–Schwarz, Parseval, and Dirichlet pigeonhole.
  3. Unconditional Quantitative Roth's Theorem (`quantitative_roth_loglog`,
     `quantitative_roth_explicit`):
       ∀ D ≥ 1, ∀ N ≥ 2 ^ (2 ^ (1040 * D)), ∀ A : Fin N → Bool,
         Is3APFreeNat A → D * natCount A < N
       ∀ N ≥ 1, ∀ A : Fin N → Bool,
         Is3APFreeNat A → natCount A * Nat.log2 (Nat.log2 N) ≤ 2080 * N

Every theorem compiles strictly inside Lean 4.36.0 core (`[propext, Classical.choice, Quot.sound]`).
-/

import UncondCrowns.RatCore

namespace UncondCrowns.QuantRoth

open UncondCrowns

/-! ## Section 1: Core Combinatorial Definitions (`Is3APFreeNat`, `natCount`, `natSum`) -/

/-- A subset `A : Fin N → Bool` is 3-AP-free iff no `x < y < z < N` with `x + z = 2 * y`
    all lie in `A`. -/
def Is3APFreeNat {N : Nat} (A : Fin N → Bool) : Prop :=
  ∀ (x y z : Fin N), x.val < y.val → y.val < z.val →
    x.val + z.val = 2 * y.val →
    ¬ (A x = true ∧ A y = true ∧ A z = true)

/-- Exact finite `Nat` sum over `Fin n`. -/
def natSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Cardinality of a boolean indicator `A : Fin N → Bool`. -/
def natCount {N : Nat} (A : Fin N → Bool) : Nat :=
  natSum (fun i => if A i then 1 else 0)

/-- Exact finite `Int` sum over `Fin n`. -/
def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem natSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem natSum_add {n : Nat} (f g : Fin n → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

theorem natSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    natSum f ≤ natSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem natSum_const {n : Nat} (c : Nat) : natSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Nat.add_mul, Nat.one_mul]

theorem natSum_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    natSum (fun i => natSum (fun j => f i j)) = natSum (fun j => natSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [natSum]
    induction n with
    | zero => rfl
    | succ n ihn => simp only [natSum, Nat.add_zero]; exact ihn (fun i _ => i.elim0)
  | succ m ih =>
    simp only [natSum, ih (fun i j => f i.castSucc j)]
    rw [← natSum_add]

theorem natSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    natSum (fun i => c * f i) = c * natSum f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Nat.mul_add]

theorem natSum_exists_ge {n : Nat} (hn : 0 < n) (f : Fin n → Nat) :
    ∃ i : Fin n, natSum f ≤ n * f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨Fin.last 0, ?_⟩
      simp [natSum]
    | succ m =>
      rcases ih (by omega) (fun i => f i.castSucc) with ⟨j, hj⟩
      by_cases hle : f j.castSucc ≤ f (Fin.last (m + 1))
      · refine ⟨Fin.last (m + 1), ?_⟩
        change natSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) ≤ (m + 2) * f (Fin.last (m + 1))
        have h1 : (m + 1) * f j.castSucc ≤ (m + 1) * f (Fin.last (m + 1)) :=
          Nat.mul_le_mul_left (m + 1) hle
        have hmul : (m + 2) * f (Fin.last (m + 1)) = (m + 1) * f (Fin.last (m + 1)) + f (Fin.last (m + 1)) := by
          rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨j.castSucc, ?_⟩
        change natSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) ≤ (m + 2) * f j.castSucc
        have hmul : (m + 2) * f j.castSucc = (m + 1) * f j.castSucc + f j.castSucc := by
          rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega

theorem natCount_le {N : Nat} (A : Fin N → Bool) : natCount A ≤ N := by
  have h := natSum_le (f := fun i : Fin N => if A i then 1 else 0) (g := fun _ => 1)
    (fun i => by cases A i <;> decide)
  rw [natSum_const, Nat.mul_one] at h; exact h

theorem natSum_indicator_single {n : Nat} (k : Fin n) :
    natSum (fun i : Fin n => if i = k then 1 else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [natSum]
    by_cases hlast : k.val = n
    · have hk : k = Fin.last n := Fin.ext hlast
      subst hk
      have h0 : natSum (fun i : Fin n => if i.castSucc = Fin.last n then 1 else 0) = 0 := by
        have hc := natSum_congr (f := fun i : Fin n => if i.castSucc = Fin.last n then 1 else 0)
          (g := fun _ => 0) (fun i => by
            have hne : i.castSucc ≠ Fin.last n := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hne])
        rw [hc, natSum_const, Nat.mul_zero]
      rw [h0]; simp
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk : k'.castSucc = k := Fin.ext rfl
      have hne : Fin.last n ≠ k := fun h => hlast (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hc := natSum_congr (f := fun i : Fin n => if i.castSucc = k then 1 else 0)
        (g := fun i : Fin n => if i = k' then 1 else 0) (fun i => by
          by_cases h : i = k'
          · subst h; simp [hk]
          · have h2 : i.castSucc ≠ k := fun he => h (Fin.ext (by
              have := congrArg Fin.val he; dsimp at this; exact this))
            simp [h, h2])
      rw [hc, ih k']

theorem intSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    intSum f = intSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih]; omega

theorem intSum_sub {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i - g i) = intSum f - intSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih]; omega

theorem intSum_const {n : Nat} (c : Int) : intSum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem intSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    intSum f ≤ intSum g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [intSum]
    exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem intSum_ofNat {n : Nat} (f : Fin n → Nat) :
    intSum (fun i => (f i : Int)) = (natSum f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, natSum, ih, Int.natCast_add]

theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum (fun i => c * f i) = c * intSum f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum, ih, Int.mul_add]

theorem intSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [intSum]
    induction n with
    | zero => rfl
    | succ n ihn => simp only [intSum, Int.add_zero]; exact ihn (fun i _ => i.elim0)
  | succ m ih =>
    simp only [intSum, ih (fun i j => f i.castSucc j)]
    rw [← intSum_add]

theorem intSum_exists_ge {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    ∃ i : Fin n, intSum f ≤ (n : Int) * f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => refine ⟨Fin.last 0, ?_⟩; simp [intSum]
    | succ m =>
      rcases ih (by omega) (fun i => f i.castSucc) with ⟨j, hj⟩
      by_cases hle : f j.castSucc ≤ f (Fin.last (m + 1))
      · refine ⟨Fin.last (m + 1), ?_⟩
        change intSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) ≤
               ((m + 2 : Nat) : Int) * f (Fin.last (m + 1))
        have h1 : ((m + 1 : Nat) : Int) * f j.castSucc ≤ ((m + 1 : Nat) : Int) * f (Fin.last (m + 1)) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have hrew : ((m + 2 : Nat) : Int) * f (Fin.last (m + 1)) =
                    ((m + 1 : Nat) : Int) * f (Fin.last (m + 1)) + f (Fin.last (m + 1)) := by
          have : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        omega
      · refine ⟨j.castSucc, ?_⟩
        change intSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) ≤
               ((m + 2 : Nat) : Int) * f j.castSucc
        have hrew : ((m + 2 : Nat) : Int) * f j.castSucc =
                    ((m + 1 : Nat) : Int) * f j.castSucc + f j.castSucc := by
          have : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        omega

/-- Finite Pigeonhole Principle: any map `Fin (Q + 1) → Fin Q` has a collision `j1 < j2`. -/
theorem fin_pigeonhole {Q : Nat} (f : Fin (Q + 1) → Fin Q) :
    ∃ j1 j2 : Fin (Q + 1), j1.val < j2.val ∧ f j1 = f j2 := by
  induction Q with
  | zero => exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ Q ih =>
    -- Check if any `i < Q + 1` collides with `Fin.last (Q + 1)`, else restrict to `Fin Q`!
    by_cases hcoll : ∃ i : Fin (Q + 1), f i.castSucc = f (Fin.last (Q + 1))
    · rcases hcoll with ⟨i, hi⟩
      exact ⟨i.castSucc, Fin.last (Q + 1), i.isLt, hi⟩
    · -- Every `i : Fin (Q + 1)` avoids `c := f (Fin.last (Q + 1))`, so compress `Fin (Q + 1)` to `Fin Q`!
      let c := f (Fin.last (Q + 1))
      let g (i : Fin (Q + 1)) : Fin Q :=
        let v := (f i.castSucc).val
        if hlt : v < c.val then ⟨v, by have := c.isLt; omega⟩
        else ⟨v - 1, by
          have hne : v ≠ c.val := fun he => hcoll ⟨i, Fin.ext he⟩
          have hv := (f i.castSucc).isLt
          omega⟩
      rcases ih g with ⟨j1, j2, hlt, heq⟩
      refine ⟨j1.castSucc, j2.castSucc, hlt, ?_⟩
      have hv := congrArg Fin.val heq
      dsimp only [g] at hv
      have hne1 : (f j1.castSucc).val ≠ c.val := fun he => hcoll ⟨j1, Fin.ext he⟩
      have hne2 : (f j2.castSucc).val ≠ c.val := fun he => hcoll ⟨j2, Fin.ext he⟩
      apply Fin.ext
      split at hv <;> split at hv <;> dsimp only at hv <;> omega

/-! ## Section 2: Unconditional Zero-Mathlib Behrend (1946) Lower Bound (`behrend_1946_lower_bound`) -/

/-- Base-`B` digit `i` of `x`. -/
def bDigit (B i x : Nat) : Nat := (x / B ^ i) % B

/-- Squared Euclidean norm of the first `d` base-`B` digits of `x`. -/
def bNormSq (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => bNormSq B d x + bDigit B d x * bDigit B d x

/-- True iff all first `d` base-`B` digits of `x` are strictly `< M`. -/
def bSmallDigits (B M : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | d + 1, x => bSmallDigits B M d x && decide (bDigit B d x < M)

theorem bSmallDigits_iff (B M d x : Nat) :
    bSmallDigits B M d x = true ↔ ∀ i < d, bDigit B i x < M := by
  induction d with
  | zero => simp [bSmallDigits]
  | succ d ih =>
    simp only [bSmallDigits, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hid : i = d
      · subst hid; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h d (Nat.lt_succ_self d)⟩

/-- Reconstruct integer from `d` base-`B` digits. -/
def bFromDigits (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, dig => bFromDigits B d dig + dig d * B ^ d

theorem bFromDigits_lt (B d : Nat) (hB : 0 < B) (dig : Nat → Nat) (hdig : ∀ i < d, dig i < B) :
    bFromDigits B d dig < B ^ d := by
  have _ := hB
  induction d with
  | zero => simp [bFromDigits]
  | succ d ih =>
    simp only [bFromDigits]
    have h1 := ih (fun i hi => hdig i (by omega))
    have h2 := hdig d (Nat.lt_succ_self d)
    have h3 : (dig d + 1) * B ^ d ≤ B * B ^ d := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm B (B ^ d), ← Nat.pow_succ] at h3
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 (dig d * B ^ d)) (by rw [Nat.add_comm]; exact h3)

theorem bFromDigits_bDigit (B d x : Nat) (hB : 0 < B) (hx : x < B ^ d) :
    bFromDigits B d (fun i => bDigit B i x) = x := by
  induction d generalizing x with
  | zero => simp only [Nat.pow_zero] at hx; simp [bFromDigits]; omega
  | succ d ih =>
    have hlow : bFromDigits B d (fun i => bDigit B i x) =
                bFromDigits B d (fun i => bDigit B i (x % B ^ d)) := by
      have hcongr : ∀ m, m ≤ d →
          bFromDigits B m (fun i => bDigit B i x) =
          bFromDigits B m (fun i => bDigit B i (x % B ^ d)) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [bFromDigits, ihm (by omega)]
          congr 2
          dsimp only [bDigit]
          have hdvd : B ^ m * B ∣ B ^ d := by
            rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow B (by omega)
          rcases hdvd with ⟨q, hq⟩
          have hr : B ^ d = (B * q) * B ^ m := by rw [hq]; ac_rfl
          rw [hr, Nat.mod_mul_left_div_self]
          exact (Nat.mod_mod_of_dvd (x / B ^ m) ⟨q, rfl⟩).symm
      exact hcongr d (Nat.le_refl d)
    have hrem : x % B ^ d < B ^ d := Nat.mod_lt x (Nat.pow_pos hB)
    have hdiv_lt : x / B ^ d < B := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hx)
    simp only [bFromDigits]
    rw [hlow, ih (x % B ^ d) hrem]
    dsimp only [bDigit]
    rw [Nat.mod_eq_of_lt hdiv_lt]
    have hdm := Nat.div_add_mod x (B ^ d)
    rw [Nat.mul_comm (x / B ^ d) (B ^ d)]
    omega

theorem bDigit_bFromDigits (B d : Nat) (hB : 0 < B) (dig : Nat → Nat) (hdig : ∀ i < d, dig i < B) :
    ∀ i < d, bDigit B i (bFromDigits B d dig) = dig i := by
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi
    have hlow := bFromDigits_lt B d hB dig (fun j hj => hdig j (by omega))
    simp only [bFromDigits, bDigit]
    by_cases hid : i = d
    · subst hid
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlow, Nat.zero_add,
          Nat.mod_eq_of_lt (hdig i (Nat.lt_succ_self i))]
    · have hilt : i < d := by omega
      have hdvd : B ^ i * B ∣ B ^ d := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow B hilt
      rcases hdvd with ⟨q, hq⟩
      have hrew : dig d * B ^ d = (dig d * (B * q)) * B ^ i := by rw [hq]; ac_rfl
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos hB)]
      have hmulB : dig d * (B * q) = (dig d * q) * B := by ac_rfl
      rw [hmulB, Nat.add_mul_mod_self_right]
      exact ih (fun j hj => hdig j (by omega)) i hilt

theorem bFromDigits_add (B d : Nat) (u v : Nat → Nat) :
    bFromDigits B d (fun i => u i + v i) = bFromDigits B d u + bFromDigits B d v := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [bFromDigits, ih, Nat.add_mul]; omega

theorem bNormSq_lt (B M d x : Nat) (hsmall : bSmallDigits B M d x = true) :
    bNormSq B d x < d * M * M + 1 := by
  induction d with
  | zero => simp [bNormSq]
  | succ d ih =>
    have hall := (bSmallDigits_iff B M (d + 1) x).mp hsmall
    simp only [bNormSq]
    have hprev := ih ((bSmallDigits_iff B M d x).mpr (fun i hi => hall i (by omega)))
    have hd := hall d (Nat.lt_succ_self d)
    have hsq : bDigit B d x * bDigit B d x < M * M := Nat.mul_lt_mul_of_lt_of_lt hd hd
    have hrew : (d + 1) * M * M = d * M * M + M * M := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [hrew]
    exact Nat.lt_trans (Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ hprev) hsq) (Nat.lt_succ_self _)

/-- **Behrend Sphere 3-AP-Free Theorem:**
    For `2 * M ≤ B` and any radius `r`, the sphere `{x < B^d | ∀ i < d, dig_i(x) < M ∧ ∑ dig_i(x)^2 = r}`
    contains ZERO nontrivial 3-term arithmetic progressions! -/
theorem behrend_sphere_3ap_free (B M d r : Nat) (hM : 0 < M) (h2M : 2 * M ≤ B) :
    Is3APFreeNat (N := B ^ d) (fun x => bSmallDigits B M d x.val && decide (bNormSq B d x.val = r)) := by
  have hB : 0 < B := by omega
  intro x y z hxy hyz hap ⟨hx, hy, hz⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hy hz
  have hdx := (bSmallDigits_iff B M d x.val).mp hx.1
  have hdy := (bSmallDigits_iff B M d y.val).mp hy.1
  have hdz := (bSmallDigits_iff B M d z.val).mp hz.1
  -- Zero carry: `dig_i(x) + dig_i(z) < 2 * M ≤ B` and `2 * dig_i(y) < 2 * M ≤ B`!
  have hsum_eq : bFromDigits B d (fun i => bDigit B i x.val + bDigit B i z.val) =
                 bFromDigits B d (fun i => bDigit B i y.val + bDigit B i y.val) := by
    rw [bFromDigits_add, bFromDigits_add,
        bFromDigits_bDigit B d x.val hB x.isLt,
        bFromDigits_bDigit B d y.val hB y.isLt,
        bFromDigits_bDigit B d z.val hB z.isLt]
    omega
  have hdig_ap (i : Nat) (hi : i < d) :
      bDigit B i x.val + bDigit B i z.val = 2 * bDigit B i y.val := by
    have h1 := bDigit_bFromDigits B d hB (fun j => bDigit B j x.val + bDigit B j z.val)
      (fun j hj => by have := hdx j hj; have := hdz j hj; omega) i hi
    have h2 := bDigit_bFromDigits B d hB (fun j => bDigit B j y.val + bDigit B j y.val)
      (fun j hj => by have := hdy j hj; omega) i hi
    rw [hsum_eq] at h1
    omega
  -- Strict convexity on `ℤ^d`: `∑ (x_i - z_i)^2 = 2*S(x) + 2*S(z) - 4*S(y) = 0`, so `x_i = z_i`!
  have hdiff_sq : ∀ m, m ≤ d →
      2 * bNormSq B m x.val + 2 * bNormSq B m z.val =
      4 * bNormSq B m y.val +
        natSum (fun i : Fin m =>
          (if bDigit B i.val x.val ≤ bDigit B i.val z.val
           then bDigit B i.val z.val - bDigit B i.val x.val
           else bDigit B i.val x.val - bDigit B i.val z.val) *
          (if bDigit B i.val x.val ≤ bDigit B i.val z.val
           then bDigit B i.val z.val - bDigit B i.val x.val
           else bDigit B i.val x.val - bDigit B i.val z.val)) := by
    intro m hm
    induction m with
    | zero => simp [bNormSq, natSum]
    | succ m ihm =>
      simp only [bNormSq, natSum]
      have hih := ihm (by omega)
      have hapm := hdig_ap m (by omega)
      have h1d : ∀ a b c : Nat, a + c = 2 * b →
          2 * (a * a) + 2 * (c * c) = 4 * (b * b) + (if a ≤ c then c - a else a - c) * (if a ≤ c then c - a else a - c) := by
        intro a b c h
        split
        · next hle =>
          have hc : c = a + (c - a) := by omega
          have h1 : 2 * (a * a) + 2 * (c * c) = (a + c) * (a + c) + (c - a) * (c - a) := by
            conv => lhs; rw [hc]
            conv => rhs; rw [hc]
            grind
          rw [h] at h1; grind
        · next hgt =>
          have ha : a = c + (a - c) := by omega
          have h1 : 2 * (a * a) + 2 * (c * c) = (a + c) * (a + c) + (a - c) * (a - c) := by
            conv => lhs; rw [ha]
            conv => rhs; rw [ha]
            grind
          rw [h] at h1; grind
      have hm1 := h1d (bDigit B m x.val) (bDigit B m y.val) (bDigit B m z.val) hapm
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  have h0 := hdiff_sq d (Nat.le_refl d)
  rw [hx.2, hy.2, hz.2] at h0
  have hsum0 : natSum (fun i : Fin d =>
      (if bDigit B i.val x.val ≤ bDigit B i.val z.val
       then bDigit B i.val z.val - bDigit B i.val x.val
       else bDigit B i.val x.val - bDigit B i.val z.val) *
      (if bDigit B i.val x.val ≤ bDigit B i.val z.val
       then bDigit B i.val z.val - bDigit B i.val x.val
       else bDigit B i.val x.val - bDigit B i.val z.val)) = 0 := by omega
  have hdig_eq (i : Nat) (hi : i < d) : bDigit B i x.val = bDigit B i z.val := by
    have hterm : ∀ m (f : Fin m → Nat), natSum f = 0 → ∀ j : Fin m, f j = 0 := by
      intro m f hf
      induction m with
      | zero => intro j; exact Fin.elim0 j
      | succ m ihm =>
        simp only [natSum] at hf
        intro j
        by_cases hj : j.val = m
        · have : j = Fin.last m := Fin.ext hj; subst this; omega
        · exact ihm (fun k => f k.castSucc) (by omega) ⟨j.val, by omega⟩
    have hsq0 := hterm d _ hsum0 ⟨i, hi⟩
    dsimp only at hsq0
    split at hsq0
    · by_cases hlt : bDigit B i x.val < bDigit B i z.val
      · have hpos : 0 < (bDigit B i z.val - bDigit B i x.val) * (bDigit B i z.val - bDigit B i x.val) :=
          Nat.mul_pos (by omega) (by omega)
        omega
      · omega
    · have hpos : 0 < (bDigit B i x.val - bDigit B i z.val) * (bDigit B i x.val - bDigit B i z.val) :=
        Nat.mul_pos (by omega) (by omega)
      omega
  have hxz : x.val = z.val := by
    rw [← bFromDigits_bDigit B d x.val hB x.isLt, ← bFromDigits_bDigit B d z.val hB z.isLt]
    have hcongr : ∀ m, m ≤ d →
        bFromDigits B m (fun i => bDigit B i x.val) = bFromDigits B m (fun i => bDigit B i z.val) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm => simp only [bFromDigits, ihm (by omega), hdig_eq m (by omega)]
    exact hcongr d (Nat.le_refl d)
  omega

/-- Exact cardinality of `{x < B^d | ∀ i < d, dig_i(x) < M}` equals `M^d`! -/
theorem count_bSmallDigits (B M d : Nat) (hM : 0 < M) (hMB : M ≤ B) :
    natCount (N := B ^ d) (fun x => bSmallDigits B M d x.val) = M ^ d := by
  have hB : 0 < B := by omega
  -- Construct an explicit bijection `enc : Fin (M^d) → Fin (B^d)`!
  -- Actually prove directly by induction on `d` using the block sum over `q < B` and `r < B^d`!
  induction d with
  | zero => simp [natCount, natSum, bSmallDigits]
  | succ d ih =>
    -- Split `Fin (B^(d+1))` into `q < B` (digit `d`) and `r < B^d` (lower `d` digits):
    -- Wait: prove `natSum (Fin (a * b)) f = ∑_{q < a} ∑_{r < b} f (q * b + r)`!
    have hsplit : ∀ (a b : Nat) (f : Fin (a * b) → Nat),
        natSum f = natSum (fun q : Fin a => natSum (fun r : Fin b =>
          f ⟨q.val * b + r.val, by
            have h1 : q.val + 1 ≤ a := q.isLt
            have hm := Nat.mul_le_mul_right b h1
            rw [Nat.add_mul, Nat.one_mul] at hm; have := r.isLt; omega⟩)) := by
      have hgen : ∀ (n1 n2 : Nat) (h : n1 = n2) (g1 : Fin n1 → Nat) (g2 : Fin n2 → Nat),
          (∀ i : Fin n1, g1 i = g2 ⟨i.val, by omega⟩) → natSum g1 = natSum g2 := by
        intro n1 n2 h; subst h; intro g1 g2 hfg; exact natSum_congr hfg
      intro a b
      induction a with
      | zero =>
        intro f
        exact hgen (0 * b) 0 (Nat.zero_mul b) f (fun i => i.elim0)
          (fun i => False.elim (Nat.not_lt_zero i.val (by simpa using i.isLt)))
      | succ a iha =>
        intro f
        have hstep : ∀ (m k : Nat) (g : Fin (m + k) → Nat),
            natSum g = natSum (fun i : Fin m => g ⟨i.val, by omega⟩) +
                       natSum (fun j : Fin k => g ⟨m + j.val, by omega⟩) := by
          intro m k
          induction k with
          | zero => intro g; simp [natSum]
          | succ k ihk =>
            intro g
            change natSum (fun i : Fin (m + k) => g ⟨i.val, by omega⟩) + g ⟨m + k, by omega⟩ =
                   natSum (fun i : Fin m => g ⟨i.val, by omega⟩) +
                   (natSum (fun j : Fin k => g ⟨m + j.val, by omega⟩) + g ⟨m + k, by omega⟩)
            rw [ihk (fun i : Fin (m + k) => g ⟨i.val, by omega⟩), Nat.add_assoc]
        have heq : (a + 1) * b = a * b + b := by rw [Nat.add_mul, Nat.one_mul]
        let f' : Fin (a * b + b) → Nat := fun i => f ⟨i.val, by rw [heq]; exact i.isLt⟩
        have hfeq : natSum f = natSum f' :=
          hgen ((a + 1) * b) (a * b + b) heq f f' (fun _ => rfl)
        rw [hfeq, hstep (a * b) b f']
        simp only [natSum]
        rw [iha (fun i : Fin (a * b) => f' ⟨i.val, by omega⟩)]
        rfl
    have hmul : B ^ (d + 1) = B * B ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    let g : Fin (B * B ^ d) → Nat := fun x => if bSmallDigits B M (d + 1) x.val then 1 else 0
    have hg_eq : natCount (N := B ^ (d + 1)) (fun x => bSmallDigits B M (d + 1) x.val) = natSum g := by
      have hgen : ∀ (n1 n2 : Nat) (h : n1 = n2) (g1 : Fin n1 → Nat) (g2 : Fin n2 → Nat),
          (∀ i : Fin n1, g1 i = g2 ⟨i.val, by omega⟩) → natSum g1 = natSum g2 := by
        intro n1 n2 h; subst h; intro g1 g2 hfg; exact natSum_congr hfg
      exact hgen (B ^ (d + 1)) (B * B ^ d) hmul _ g (fun _ => rfl)
    rw [hg_eq, hsplit B (B ^ d) g]
    have hinner (q : Fin B) :
        natSum (fun r : Fin (B ^ d) => g ⟨q.val * B ^ d + r.val, by
          have h1 : q.val + 1 ≤ B := q.isLt
          have hm := Nat.mul_le_mul_right (B ^ d) h1
          rw [Nat.add_mul, Nat.one_mul] at hm; have := r.isLt; omega⟩) =
        if q.val < M then M ^ d else 0 := by
      have hdig_top (r : Fin (B ^ d)) : bDigit B d (q.val * B ^ d + r.val) = q.val := by
        dsimp only [bDigit]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt r.isLt,
            Nat.zero_add, Nat.mod_eq_of_lt q.isLt]
      have hdig_low (r : Fin (B ^ d)) :
          bSmallDigits B M d (q.val * B ^ d + r.val) = bSmallDigits B M d r.val := by
        have hiff : ∀ i < d, bDigit B i (q.val * B ^ d + r.val) = bDigit B i r.val := by
          intro i hi
          dsimp only [bDigit]
          have hdvd : B ^ i * B ∣ B ^ d := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow B hi
          rcases hdvd with ⟨k, hk⟩
          have hrew : q.val * B ^ d = (q.val * (B * k)) * B ^ i := by rw [hk]; ac_rfl
          rw [Nat.add_comm, hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos hB)]
          have hmulB : q.val * (B * k) = (q.val * k) * B := by ac_rfl
          rw [hmulB, Nat.add_mul_mod_self_right]
        cases h1 : bSmallDigits B M d (q.val * B ^ d + r.val) <;> cases h2 : bSmallDigits B M d r.val
        · rfl
        · exfalso
          have hr := (bSmallDigits_iff B M d r.val).mp h2
          have hl := (bSmallDigits_iff B M d (q.val * B ^ d + r.val)).mpr (fun i hi => by rw [hiff i hi]; exact hr i hi)
          rw [hl] at h1; exact Bool.noConfusion h1
        · exfalso
          have hl := (bSmallDigits_iff B M d (q.val * B ^ d + r.val)).mp h1
          have hr := (bSmallDigits_iff B M d r.val).mpr (fun i hi => by rw [← hiff i hi]; exact hl i hi)
          rw [hr] at h2; exact Bool.noConfusion h2
        · rfl
      by_cases hqM : q.val < M
      · simp only [hqM, ↓reduceIte]
        have hc : natSum (fun r : Fin (B ^ d) => g ⟨q.val * B ^ d + r.val, by
            have h1 : q.val + 1 ≤ B := q.isLt
            have hm := Nat.mul_le_mul_right (B ^ d) h1
            rw [Nat.add_mul, Nat.one_mul] at hm; have := r.isLt; omega⟩) =
            natSum (fun r : Fin (B ^ d) => if bSmallDigits B M d r.val then 1 else 0) :=
          natSum_congr (fun r => by
            have hbool : bSmallDigits B M (d + 1) (q.val * B ^ d + r.val) = bSmallDigits B M d r.val := by
              simp only [bSmallDigits, hdig_low r, hdig_top r, hqM, decide_true, Bool.and_true]
            dsimp only [g]; rw [hbool])
        rw [hc]; exact ih
      · simp only [hqM, ↓reduceIte]
        have hc : natSum (fun r : Fin (B ^ d) => g ⟨q.val * B ^ d + r.val, by
            have h1 : q.val + 1 ≤ B := q.isLt
            have hm := Nat.mul_le_mul_right (B ^ d) h1
            rw [Nat.add_mul, Nat.one_mul] at hm; have := r.isLt; omega⟩) =
            natSum (fun _ : Fin (B ^ d) => 0) :=
          natSum_congr (fun r => by
            have hbool : bSmallDigits B M (d + 1) (q.val * B ^ d + r.val) = false := by
              have hqf : decide (q.val < M) = false := decide_eq_false hqM
              simp only [bSmallDigits, hdig_top r, hqf, Bool.and_false]
            dsimp only [g]; rw [hbool]; rfl)
        rw [hc, natSum_const, Nat.mul_zero]
    rw [natSum_congr hinner]
    have hcount_lt : ∀ (n m c : Nat), m ≤ n →
        natSum (fun q : Fin n => if q.val < m then c else 0) = m * c := by
      intro n m c hmn
      induction n generalizing m with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; simp [natSum]
      | succ n ihn =>
        simp only [natSum]
        by_cases hmn' : m ≤ n
        · have hnot : ¬ (n < m) := by omega
          simp only [Fin.last, hnot, ↓reduceIte, Nat.add_zero]
          exact ihn m hmn'
        · have hme : m = n + 1 := by omega
          subst hme
          have hlt : n < n + 1 := Nat.lt_succ_self n
          simp only [Fin.last, hlt, ↓reduceIte]
          have hc : natSum (fun q : Fin n => if q.castSucc.val < n + 1 then c else 0) =
                    natSum (fun q : Fin n => if q.val < n then c else 0) :=
            natSum_congr (fun q => by
              have h1 : q.castSucc.val < n + 1 := Nat.lt_succ_of_lt q.isLt
              have h2 : q.val < n := q.isLt
              simp only [h1, h2, ↓reduceIte])
          rw [hc, ihn n (Nat.le_refl n), Nat.add_mul, Nat.one_mul]
    rw [hcount_lt B M (M ^ d) hMB, Nat.pow_succ, Nat.mul_comm]

/-- **Theorem 1 (Unconditional Zero-Mathlib Behrend 1946 Lower Bound):**
    For EVERY `N ≥ 16`, there exists a 3-AP-free subset `A : Fin N → Bool` with
    `N ≤ natCount A * (2 ^ (4 * Nat.sqrt (Nat.log2 N) + 3) * Nat.sqrt (Nat.log2 N))`,
    i.e., `r_3(N) ≥ N / (2^{4√(log₂ N) + 3} √(log₂ N))`! -/
theorem behrend_1946_lower_bound (N : Nat) (hN : 16 ≤ N) :
    ∃ A : Fin N → Bool, Is3APFreeNat A ∧
      N ≤ natCount A * (2 ^ (4 * Nat.sqrt (Nat.log2 N) + 3) * Nat.sqrt (Nat.log2 N)) := by
  let L := Nat.log2 N
  have hL4 : 4 ≤ L := by
    dsimp only [L]
    have h1 : 2 ^ 4 ≤ N := by omega
    exact (Nat.le_log2 (by omega)).mpr h1
  let d := Nat.sqrt L
  have hd2 : 2 ≤ d := by
    apply Classical.byContradiction; intro h
    have h1 : d + 1 ≤ 2 := by omega
    have h2 : (d + 1) * (d + 1) ≤ 4 := Nat.mul_le_mul h1 h1
    have hlt : L < (d + 1) * (d + 1) := Nat.lt_succ_sqrt L
    omega
  let s := L / d
  have hs2 : 2 ≤ s := by
    have hdd : d * d ≤ L := Nat.sqrt_le L
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
    have hdm := Nat.div_add_mod L d
    have hrm := Nat.mod_lt L (by omega : 0 < d)
    dsimp only [s]; by_cases hlt : L / d < 2
    · have : d * (L / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
      omega
    · omega
  have hs_le : s ≤ d + 2 := by
    have hlt := Nat.lt_succ_sqrt L
    have hdm := Nat.div_add_mod L d
    dsimp only [d, s] at *
    have hsq : (Nat.sqrt L + 1) * (Nat.sqrt L + 1) = Nat.sqrt L * (Nat.sqrt L + 2) + 1 := by grind
    rw [hsq] at hlt
    have hLle : L ≤ Nat.sqrt L * (Nat.sqrt L + 2) := by omega
    by_cases hgt : Nat.sqrt L + 2 < L / Nat.sqrt L
    · have h1 : Nat.sqrt L * (Nat.sqrt L + 3) ≤ Nat.sqrt L * (L / Nat.sqrt L) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : Nat.sqrt L * (Nat.sqrt L + 3) = Nat.sqrt L * (Nat.sqrt L + 2) + Nat.sqrt L := by grind
      omega
    · omega
  let B := 2 ^ s
  let M := 2 ^ (s - 1)
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  have h2M : 2 * M = B := by
    dsimp only [B, M]
    have hs1 : s = (s - 1) + 1 := by omega
    conv => rhs; rw [hs1]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hBd_le : B ^ d ≤ N := by
    have h1 : B ^ d = 2 ^ (s * d) := by dsimp only [B]; rw [← Nat.pow_mul]
    have hsd : s * d ≤ L := by rw [Nat.mul_comm]; exact Nat.mul_div_le L d
    have h2L : 2 ^ L ≤ N := Nat.log2_self_le (by omega)
    rw [h1]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hsd) h2L
  -- Pigeonhole over all `R = d * M^2 + 1` spheres inside `Fin (B^d)`!
  let R := d * M * M + 1
  have hRpos : 0 < R := by omega
  let sphereCount (r : Fin R) : Nat :=
    natCount (N := B ^ d) (fun x => bSmallDigits B M d x.val && decide (bNormSq B d x.val = r.val))
  have hsum_spheres : natSum sphereCount = M ^ d := by
    dsimp only [sphereCount, natCount]
    rw [natSum_swap]
    have hpt (x : Fin (B ^ d)) :
        natSum (fun r : Fin R => if (bSmallDigits B M d x.val && decide (bNormSq B d x.val = r.val)) then 1 else 0) =
        if bSmallDigits B M d x.val then 1 else 0 := by
      cases hsx : bSmallDigits B M d x.val with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [natSum_const, Nat.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        have hlt : bNormSq B d x.val < R := bNormSq_lt B M d x.val hsx
        let k : Fin R := ⟨bNormSq B d x.val, hlt⟩
        have hc : natSum (fun r : Fin R => if decide (bNormSq B d x.val = r.val) = true then 1 else 0) =
                  natSum (fun r : Fin R => if r = k then 1 else 0) :=
          natSum_congr (fun r => by
            by_cases h : r = k
            · subst h; simp only [k, decide_true, ↓reduceIte]
            · have hne : bNormSq B d x.val ≠ r.val := fun he => h (Fin.ext he.symm)
              have hf : decide (bNormSq B d x.val = r.val) = false := decide_eq_false hne
              simp only [h, hf, Bool.false_eq_true, ↓reduceIte])
        rw [hc, natSum_indicator_single k]
    rw [natSum_congr hpt]
    exact count_bSmallDigits B M d hMpos (by omega)
  rcases natSum_exists_ge hRpos sphereCount with ⟨r₀, hr₀⟩
  rw [hsum_spheres] at hr₀
  -- Embed the winning sphere `S ⊆ Fin (B^d)` into `Fin N`!
  let A (x : Fin N) : Bool :=
    if x.val < B ^ d then bSmallDigits B M d x.val && decide (bNormSq B d x.val = r₀.val) else false
  have hA_free : Is3APFreeNat A := by
    intro x y z hxy hyz hap ⟨hx, hy, hz⟩
    dsimp only [A] at hx hy hz
    split at hx; · next hxlt =>
      split at hy; · next hylt =>
        split at hz; · next hzlt =>
          exact behrend_sphere_3ap_free B M d r₀.val hMpos (by omega)
            ⟨x.val, hxlt⟩ ⟨y.val, hylt⟩ ⟨z.val, hzlt⟩ hxy hyz hap ⟨hx, hy, hz⟩
        · exact Bool.noConfusion hz
      · exact Bool.noConfusion hy
    · exact Bool.noConfusion hx
  have hA_count : natCount A = sphereCount r₀ := by
    -- Split `Fin N` at `B ^ d ≤ N`!
    have hsplit : ∀ (m k : Nat) (h : m ≤ k) (f : Fin k → Nat),
        (∀ i : Fin k, m ≤ i.val → f i = 0) →
        natSum f = natSum (fun i : Fin m => f ⟨i.val, by omega⟩) := by
      intro m k h f hzero
      induction k with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; rfl
      | succ k ihk =>
        by_cases hmk : m = k + 1
        · subst hmk; rfl
        · simp only [natSum, hzero (Fin.last k) (by simp; omega), Nat.add_zero]
          exact ihk (by omega) (fun i => f i.castSucc) (fun i hi => hzero i.castSucc hi)
    dsimp only [natCount, sphereCount]
    rw [hsplit (B ^ d) N hBd_le (fun x => if A x then 1 else 0) (fun x hx => by
      dsimp only [A]
      have hnot : ¬ (x.val < B ^ d) := by omega
      simp [hnot])]
    exact natSum_congr (fun x : Fin (B ^ d) => by dsimp only [A]; simp [x.isLt])
  refine ⟨A, hA_free, ?_⟩
  rw [hA_count]
  -- Pure `Nat` bound: `N ≤ 2^(L+1) ≤ 2^(d*s + d) = 2^(2d) * M^d ≤ 2^(2d) * R * sphereCount r₀ ≤ ...`!
  have hN_lt : N < 2 ^ (L + 1) := by dsimp only [L]; exact Nat.lt_log2_self
  have hL_le : L + 1 ≤ s * d + d := by
    have hdm := Nat.div_add_mod L d
    have hrm := Nat.mod_lt L (by omega : 0 < d)
    dsimp only [s]; rw [Nat.mul_comm (L / d) d]; omega
  have hMd : M ^ d = 2 ^ ((s - 1) * d) := by dsimp only [M]; rw [← Nat.pow_mul]
  have hN_Md : N ≤ 2 ^ (2 * d) * M ^ d := by
    have h1 : N ≤ 2 ^ (s * d + d) := Nat.le_trans (Nat.le_of_lt hN_lt) (Nat.pow_le_pow_right (by omega) hL_le)
    have h2 : s * d + d = 2 * d + (s - 1) * d := by
      have hs1 : s = (s - 1) + 1 := by omega
      conv => lhs; rw [hs1, Nat.add_mul, Nat.one_mul]
      omega
    rw [hMd, ← Nat.pow_add, ← h2]; exact h1
  have hR_le : R ≤ d * 2 ^ (2 * s - 1) := by
    dsimp only [R, M]
    have hMM : 2 ^ (s - 1) * 2 ^ (s - 1) = 2 ^ (2 * s - 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hrew : d * 2 ^ (s - 1) * 2 ^ (s - 1) = d * 2 ^ (2 * s - 2) := by rw [Nat.mul_assoc, hMM]
    have h2pow : 2 ^ (2 * s - 1) = 2 * 2 ^ (2 * s - 2) := by
      have : 2 * s - 1 = (2 * s - 2) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ d * 2 ^ (2 * s - 2) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    rw [hrew, h2pow]
    have : d * (2 * 2 ^ (2 * s - 2)) = 2 * (d * 2 ^ (2 * s - 2)) := by ac_rfl
    omega
  have hexp_le : 2 * d + (2 * s - 1) ≤ 4 * d + 3 := by omega
  calc N ≤ 2 ^ (2 * d) * M ^ d := hN_Md
    _ ≤ 2 ^ (2 * d) * (R * sphereCount r₀) := Nat.mul_le_mul_left _ hr₀
    _ ≤ 2 ^ (2 * d) * ((d * 2 ^ (2 * s - 1)) * sphereCount r₀) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR_le)
    _ = sphereCount r₀ * ((2 ^ (2 * d) * 2 ^ (2 * s - 1)) * d) := by ac_rfl
    _ = sphereCount r₀ * (2 ^ (2 * d + (2 * s - 1)) * d) := by rw [Nat.pow_add]
    _ ≤ sphereCount r₀ * (2 ^ (4 * d + 3) * d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) hexp_le))

/-! ## Section 3: Exact `QGauss` Ring Algebra, Complex Cauchy–Schwarz, & Stereographic `2^m`-th Roots -/

namespace QGaussExtra

open QRat QGauss

theorem qrat_ofNat_nonneg (n : Nat) : (0 : QRat) ≤ QRat.ofNat n :=
  (QRat.zero_le_iff _).mpr (Int.natCast_nonneg n)

theorem qrat_mkFrac_nonneg (n : Int) (d : Nat) (hd : 0 < d) (hn : 0 ≤ n) :
    (0 : QRat) ≤ QRat.mkFrac n d hd :=
  (QRat.zero_le_iff _).mpr hn

theorem eqv_refl (z : QGauss) : z ≈g z := ⟨QRat.eqv_refl _, QRat.eqv_refl _⟩
theorem eqv_symm {z w : QGauss} (h : z ≈g w) : w ≈g z := ⟨QRat.eqv_symm h.1, QRat.eqv_symm h.2⟩
theorem eqv_trans {z w u : QGauss} (h1 : z ≈g w) (h2 : w ≈g u) : z ≈g u :=
  ⟨QRat.eqv_trans h1.1 h2.1, QRat.eqv_trans h1.2 h2.2⟩

theorem eqv_add_congr {a a' b b' : QGauss} (ha : a ≈g a') (hb : b ≈g b') : a + b ≈g a' + b' :=
  ⟨QRat.eqv_add_congr ha.1 hb.1, QRat.eqv_add_congr ha.2 hb.2⟩

theorem eqv_neg_congr {a a' : QGauss} (ha : a ≈g a') : -a ≈g -a' :=
  ⟨QRat.eqv_neg_congr ha.1, QRat.eqv_neg_congr ha.2⟩

theorem eqv_sub_congr {a a' b b' : QGauss} (ha : a ≈g a') (hb : b ≈g b') : a - b ≈g a' - b' :=
  ⟨QRat.eqv_sub_congr ha.1 hb.1, QRat.eqv_sub_congr ha.2 hb.2⟩

theorem eqv_mul_congr {a a' b b' : QGauss} (ha : a ≈g a') (hb : b ≈g b') : a * b ≈g a' * b' :=
  ⟨QRat.eqv_sub_congr (QRat.eqv_mul_congr ha.1 hb.1) (QRat.eqv_mul_congr ha.2 hb.2),
   QRat.eqv_add_congr (QRat.eqv_mul_congr ha.1 hb.2) (QRat.eqv_mul_congr ha.2 hb.1)⟩

theorem eqv_conj_congr {a a' : QGauss} (ha : a ≈g a') : a.conj ≈g a'.conj :=
  ⟨ha.1, QRat.eqv_neg_congr ha.2⟩

/-- Fast integer-clearing helper for `QRat.eqv` polynomial identities! -/
theorem qrat_eqv_of_int {a b : QRat} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) : a ≈q b := h

theorem add_comm_eqv (z w : QGauss) : z + w ≈g w + z :=
  ⟨QRat.add_comm_eqv _ _, QRat.add_comm_eqv _ _⟩

theorem add_assoc_eqv (a b c : QGauss) : (a + b) + c ≈g a + (b + c) :=
  ⟨QRat.add_assoc_eqv _ _ _, QRat.add_assoc_eqv _ _ _⟩

theorem add_zero_eqv (z : QGauss) : z + QGauss.zero ≈g z :=
  ⟨QRat.add_zero_eqv _, QRat.add_zero_eqv _⟩

theorem zero_add_eqv (z : QGauss) : QGauss.zero + z ≈g z :=
  ⟨QRat.zero_add_eqv _, QRat.zero_add_eqv _⟩

theorem add_neg_eqv (z : QGauss) : z + (-z) ≈g QGauss.zero :=
  ⟨QRat.add_neg_eqv _, QRat.add_neg_eqv _⟩

theorem sub_self_eqv (z : QGauss) : z - z ≈g QGauss.zero :=
  ⟨QRat.add_neg_eqv _, QRat.add_neg_eqv _⟩

theorem mul_comm_eqv (z w : QGauss) : z * w ≈g w * z :=
  ⟨QRat.eqv_sub_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _),
   QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _))
     (QRat.add_comm_eqv _ _)⟩

theorem mul_one_eqv (z : QGauss) : z * QGauss.one ≈g z := by
  constructor
  · change z.re * 1 - z.im * 0 ≈q z.re
    have h1 := QRat.mul_one_eqv z.re
    have h2 := QRat.mul_zero_eqv z.im
    have h3 : -(z.im * 0) ≈q 0 := by
      have := QRat.eqv_neg_congr h2
      exact QRat.eqv_trans this (by unfold QRat.eqv; decide)
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 h3) (QRat.add_zero_eqv z.re)
  · change z.re * 0 + z.im * 1 ≈q z.im
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_zero_eqv z.re) (QRat.mul_one_eqv z.im))
      (QRat.zero_add_eqv z.im)

theorem one_mul_eqv (z : QGauss) : QGauss.one * z ≈g z :=
  eqv_trans (mul_comm_eqv _ _) (mul_one_eqv z)

theorem mul_zero_eqv (z : QGauss) : z * QGauss.zero ≈g QGauss.zero := by
  constructor
  · change z.re * 0 - z.im * 0 ≈q 0
    have h1 := QRat.mul_zero_eqv z.re
    have h2 : -(z.im * 0) ≈q 0 := QRat.eqv_trans (QRat.eqv_neg_congr (QRat.mul_zero_eqv z.im))
      (by unfold QRat.eqv; decide : -(0 : QRat) ≈q 0)
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 h2) (QRat.add_zero_eqv 0)
  · change z.re * 0 + z.im * 0 ≈q 0
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_zero_eqv z.re) (QRat.mul_zero_eqv z.im))
      (QRat.add_zero_eqv 0)

theorem zero_mul_eqv (z : QGauss) : QGauss.zero * z ≈g QGauss.zero :=
  eqv_trans (mul_comm_eqv _ _) (mul_zero_eqv z)

/-- Helper: integer-level ring identity for `QRat` arithmetic via `grind` on cleared denominators. -/
theorem mul_assoc_eqv (a b c : QGauss) : (a * b) * c ≈g a * (b * c) := by
  constructor
  · unfold QRat.eqv
    change (((a.re.num * b.re.num * (a.im.den * b.im.den : Nat) +
              -(a.im.num * b.im.num) * (a.re.den * b.re.den : Nat)) * c.re.num) *
            ((a.re.den * b.im.den * (a.im.den * b.re.den) * c.im.den : Nat) : Int) +
            (-((a.re.num * b.im.num * (a.im.den * b.re.den : Nat) +
                a.im.num * b.re.num * (a.re.den * b.im.den : Nat)) * c.im.num)) *
            ((a.re.den * b.re.den * (a.im.den * b.im.den) * c.re.den : Nat) : Int)) *
           (((a.re.den * (b.re.den * c.re.den * (b.im.den * c.im.den))) *
             (a.im.den * (b.re.den * c.im.den * (b.im.den * c.re.den))) : Nat) : Int) =
           ((a.re.num * (b.re.num * c.re.num * (b.im.den * c.im.den : Nat) +
                         -(b.im.num * c.im.num) * (b.re.den * c.re.den : Nat))) *
            ((a.im.den * (b.re.den * c.im.den * (b.im.den * c.re.den)) : Nat) : Int) +
            (-(a.im.num * (b.re.num * c.im.num * (b.im.den * c.re.den : Nat) +
                           b.im.num * c.re.num * (b.re.den * c.im.den : Nat)))) *
            ((a.re.den * (b.re.den * c.re.den * (b.im.den * c.im.den)) : Nat) : Int)) *
           ((((a.re.den * b.re.den * (a.im.den * b.im.den)) * c.re.den) *
             ((a.re.den * b.im.den * (a.im.den * b.re.den)) * c.im.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    generalize a.re.num = ar; generalize a.im.num = ai
    generalize b.re.num = br; generalize b.im.num = bi
    generalize c.re.num = cr; generalize c.im.num = ci
    generalize (a.re.den : Int) = dar; generalize (a.im.den : Int) = dai
    generalize (b.re.den : Int) = dbr; generalize (b.im.den : Int) = dbi
    generalize (c.re.den : Int) = dcr; generalize (c.im.den : Int) = dci
    -- Factor out common `D = dar*dai*dbr*dbi*dcr*dci`: set `A_r = ar*dai`, `A_i = ai*dar`, etc.!
    have hl : (ar * br * (dai * dbi) + -(ai * bi) * (dar * dbr)) * cr * (dar * dbi * (dai * dbr) * dci) +
              -((ar * bi * (dai * dbr) + ai * br * (dar * dbi)) * ci) * (dar * dbr * (dai * dbi) * dcr) =
              ((ar * dai) * (br * dbi) - (ai * dar) * (bi * dbr)) * (cr * dci) * (dar * dai * dbr * dbi) -
              ((ar * dai) * (bi * dbr) + (ai * dar) * (br * dbi)) * (ci * dcr) * (dar * dai * dbr * dbi) := by
      grind
    have hr : ar * (br * cr * (dbi * dci) + -(bi * ci) * (dbr * dcr)) * (dai * (dbr * dci * (dbi * dcr))) +
              -(ai * (br * ci * (dbi * dcr) + bi * cr * (dbr * dci))) * (dar * (dbr * dcr * (dbi * dci))) =
              (ar * dai) * ((br * dbi) * (cr * dci) - (bi * dbr) * (ci * dcr)) * (dbr * dbi * dcr * dci) -
              (ai * dar) * ((br * dbi) * (ci * dcr) + (bi * dbr) * (cr * dci)) * (dbr * dbi * dcr * dci) := by
      grind
    rw [hl, hr]
    have hd : dar * (dbr * dcr * (dbi * dci)) * (dai * (dbr * dci * (dbi * dcr))) =
              (dar * dai) * (dbr * dbi * dcr * dci) * (dbr * dbi * dcr * dci) := by ac_rfl
    have hd2 : dar * dbr * (dai * dbi) * dcr * (dar * dbi * (dai * dbr) * dci) =
               (dar * dai * dbr * dbi) * (dar * dai * dbr * dbi) * (dcr * dci) := by ac_rfl
    rw [hd, hd2]
    generalize ar * dai = Ar; generalize ai * dar = Ai
    generalize br * dbi = Br; generalize bi * dbr = Bi
    generalize cr * dci = Cr; generalize ci * dcr = Ci
    have hpoly : ((Ar * Br - Ai * Bi) * Cr - (Ar * Bi + Ai * Br) * Ci) =
                 (Ar * (Br * Cr - Bi * Ci) - Ai * (Br * Ci + Bi * Cr)) := by grind
    have hL : ((Ar * Br - Ai * Bi) * Cr * (dar * dai * dbr * dbi) -
               (Ar * Bi + Ai * Br) * Ci * (dar * dai * dbr * dbi)) =
              ((Ar * Br - Ai * Bi) * Cr - (Ar * Bi + Ai * Br) * Ci) * (dar * dai * dbr * dbi) := by grind
    have hR : (Ar * (Br * Cr - Bi * Ci) * (dbr * dbi * dcr * dci) -
               Ai * (Br * Ci + Bi * Cr) * (dbr * dbi * dcr * dci)) =
              (Ar * (Br * Cr - Bi * Ci) - Ai * (Br * Ci + Bi * Cr)) * (dbr * dbi * dcr * dci) := by grind
    rw [hL, hR, hpoly]
    generalize (Ar * (Br * Cr - Bi * Ci) - Ai * (Br * Ci + Bi * Cr)) = P
    ac_rfl
  · -- Imaginary part identically by `Ar, Ai, Br, Bi, Cr, Ci`!
    unfold QRat.eqv
    change (((a.re.num * b.re.num * (a.im.den * b.im.den : Nat) +
              -(a.im.num * b.im.num) * (a.re.den * b.re.den : Nat)) * c.im.num) *
            ((a.re.den * b.im.den * (a.im.den * b.re.den) * c.re.den : Nat) : Int) +
            ((a.re.num * b.im.num * (a.im.den * b.re.den : Nat) +
              a.im.num * b.re.num * (a.re.den * b.im.den : Nat)) * c.re.num) *
            ((a.re.den * b.re.den * (a.im.den * b.im.den) * c.im.den : Nat) : Int)) *
           (((a.re.den * (b.re.den * c.im.den * (b.im.den * c.re.den))) *
             (a.im.den * (b.re.den * c.re.den * (b.im.den * c.im.den))) : Nat) : Int) =
           ((a.re.num * (b.re.num * c.im.num * (b.im.den * c.re.den : Nat) +
                         b.im.num * c.re.num * (b.re.den * c.im.den : Nat))) *
            ((a.im.den * (b.re.den * c.re.den * (b.im.den * c.im.den)) : Nat) : Int) +
            (a.im.num * (b.re.num * c.re.num * (b.im.den * c.im.den : Nat) +
                         -(b.im.num * c.im.num) * (b.re.den * c.re.den : Nat))) *
            ((a.re.den * (b.re.den * c.im.den * (b.im.den * c.re.den)) : Nat) : Int)) *
           ((((a.re.den * b.re.den * (a.im.den * b.im.den)) * c.im.den) *
             ((a.re.den * b.im.den * (a.im.den * b.re.den)) * c.re.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    generalize a.re.num = ar; generalize a.im.num = ai
    generalize b.re.num = br; generalize b.im.num = bi
    generalize c.re.num = cr; generalize c.im.num = ci
    generalize (a.re.den : Int) = dar; generalize (a.im.den : Int) = dai
    generalize (b.re.den : Int) = dbr; generalize (b.im.den : Int) = dbi
    generalize (c.re.den : Int) = dcr; generalize (c.im.den : Int) = dci
    have hl : (ar * br * (dai * dbi) + -(ai * bi) * (dar * dbr)) * ci * (dar * dbi * (dai * dbr) * dcr) +
              (ar * bi * (dai * dbr) + ai * br * (dar * dbi)) * cr * (dar * dbr * (dai * dbi) * dci) =
              ((ar * dai) * (br * dbi) - (ai * dar) * (bi * dbr)) * (ci * dcr) * (dar * dai * dbr * dbi) +
              ((ar * dai) * (bi * dbr) + (ai * dar) * (br * dbi)) * (cr * dci) * (dar * dai * dbr * dbi) := by
      grind
    have hr : ar * (br * ci * (dbi * dcr) + bi * cr * (dbr * dci)) * (dai * (dbr * dcr * (dbi * dci))) +
              ai * (br * cr * (dbi * dci) + -(bi * ci) * (dbr * dcr)) * (dar * (dbr * dci * (dbi * dcr))) =
              (ar * dai) * ((br * dbi) * (ci * dcr) + (bi * dbr) * (cr * dci)) * (dbr * dbi * dcr * dci) +
              (ai * dar) * ((br * dbi) * (cr * dci) - (bi * dbr) * (ci * dcr)) * (dbr * dbi * dcr * dci) := by
      grind
    rw [hl, hr]
    have hd : dar * (dbr * dci * (dbi * dcr)) * (dai * (dbr * dcr * (dbi * dci))) =
              (dar * dai) * (dbr * dbi * dcr * dci) * (dbr * dbi * dcr * dci) := by ac_rfl
    have hd2 : dar * dbr * (dai * dbi) * dci * (dar * dbi * (dai * dbr) * dcr) =
               (dar * dai * dbr * dbi) * (dar * dai * dbr * dbi) * (dcr * dci) := by ac_rfl
    rw [hd, hd2]
    generalize ar * dai = Ar; generalize ai * dar = Ai
    generalize br * dbi = Br; generalize bi * dbr = Bi
    generalize cr * dci = Cr; generalize ci * dcr = Ci
    have hpoly : ((Ar * Br - Ai * Bi) * Ci + (Ar * Bi + Ai * Br) * Cr) =
                 (Ar * (Br * Ci + Bi * Cr) + Ai * (Br * Cr - Bi * Ci)) := by grind
    have hL : ((Ar * Br - Ai * Bi) * Ci * (dar * dai * dbr * dbi) +
               (Ar * Bi + Ai * Br) * Cr * (dar * dai * dbr * dbi)) =
              ((Ar * Br - Ai * Bi) * Ci + (Ar * Bi + Ai * Br) * Cr) * (dar * dai * dbr * dbi) := by grind
    have hR : (Ar * (Br * Ci + Bi * Cr) * (dbr * dbi * dcr * dci) +
               Ai * (Br * Cr - Bi * Ci) * (dbr * dbi * dcr * dci)) =
              (Ar * (Br * Ci + Bi * Cr) + Ai * (Br * Cr - Bi * Ci)) * (dbr * dbi * dcr * dci) := by grind
    rw [hL, hR, hpoly]
    generalize (Ar * (Br * Ci + Bi * Cr) + Ai * (Br * Cr - Bi * Ci)) = P
    ac_rfl

theorem mul_add_eqv (a b c : QGauss) : a * (b + c) ≈g a * b + a * c := by
  have hre : a.re * (b.re + c.re) - a.im * (b.im + c.im) ≈q
             (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) := by
    have h1 := QRat.mul_add_eqv a.re b.re c.re
    have h2 := QRat.mul_add_eqv a.im b.im c.im
    have hneg_add (x y : QRat) : -(x + y) ≈q -x + -y := by
      unfold QRat.eqv
      change (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
             ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
      congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
    have hswap (A B C D : QRat) : (A + B) + (C + D) ≈q (A + C) + (B + D) := by
      refine QRat.eqv_trans (QRat.add_assoc_eqv A B (C + D)) ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl A)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv B C D))
          (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv B C) (QRat.eqv_refl D))
            (QRat.add_assoc_eqv C B D)))) ?_
      exact QRat.eqv_symm (QRat.add_assoc_eqv A C (B + D))
    exact QRat.eqv_trans
      (QRat.eqv_add_congr h1 (QRat.eqv_trans (QRat.eqv_neg_congr h2) (hneg_add _ _)))
      (hswap _ _ _ _)
  have him : a.re * (b.im + c.im) + a.im * (b.re + c.re) ≈q
             (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) := by
    have hswap (A B C D : QRat) : (A + B) + (C + D) ≈q (A + C) + (B + D) := by
      refine QRat.eqv_trans (QRat.add_assoc_eqv A B (C + D)) ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl A)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv B C D))
          (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv B C) (QRat.eqv_refl D))
            (QRat.add_assoc_eqv C B D)))) ?_
      exact QRat.eqv_symm (QRat.add_assoc_eqv A C (B + D))
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_add_eqv a.re b.im c.im)
      (QRat.mul_add_eqv a.im b.re c.re)) (hswap _ _ _ _)
  exact ⟨hre, him⟩

theorem add_mul_eqv (a b c : QGauss) : (a + b) * c ≈g a * c + b * c :=
  eqv_trans (mul_comm_eqv (a + b) c)
    (eqv_trans (mul_add_eqv c a b) (eqv_add_congr (mul_comm_eqv c a) (mul_comm_eqv c b)))

theorem mul_neg_eqv (a b : QGauss) : a * (-b) ≈g -(a * b) := by
  have qneg (x y : QRat) : x * (-y) ≈q -(x * y) := by
    unfold QRat.eqv; change x.num * (-y.num) * ((x.den * y.den : Nat) : Int) =
      (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_neg]
  have qneg_add (x y : QRat) : -(x + y) ≈q -x + -y := by
    unfold QRat.eqv
    change (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
           ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
    congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
  constructor
  · change a.re * (-b.re) + -(a.im * (-b.im)) ≈q -(a.re * b.re + -(a.im * b.im))
    exact QRat.eqv_trans (QRat.eqv_add_congr (qneg _ _) (QRat.eqv_neg_congr (qneg _ _)))
      (QRat.eqv_symm (qneg_add _ _))
  · change a.re * (-b.im) + a.im * (-b.re) ≈q -(a.re * b.im + a.im * b.re)
    exact QRat.eqv_trans (QRat.eqv_add_congr (qneg _ _) (qneg _ _))
      (QRat.eqv_symm (qneg_add _ _))

theorem mul_sub_eqv (a b c : QGauss) : a * (b - c) ≈g a * b - a * c :=
  eqv_trans (mul_add_eqv a b (-c)) (eqv_add_congr (eqv_refl _) (mul_neg_eqv a c))

theorem sub_mul_eqv (a b c : QGauss) : (a - b) * c ≈g a * c - b * c :=
  eqv_trans (mul_comm_eqv (a - b) c)
    (eqv_trans (mul_sub_eqv c a b) (eqv_sub_congr (mul_comm_eqv c a) (mul_comm_eqv c b)))

theorem conj_mul_eqv (z w : QGauss) : (z * w).conj ≈g z.conj * w.conj := by
  have qnn (x y : QRat) : (-x) * (-y) ≈q x * y := by
    unfold QRat.eqv; change (-x.num) * (-y.num) * ((x.den * y.den : Nat) : Int) =
      (x.num * y.num) * ((x.den * y.den : Nat) : Int)
    rw [Int.neg_mul_neg]
  have qnr (x y : QRat) : x * (-y) ≈q -(x * y) := by
    unfold QRat.eqv; change x.num * (-y.num) * ((x.den * y.den : Nat) : Int) =
      (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_neg]
  have qnl (x y : QRat) : (-x) * y ≈q -(x * y) := by
    unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
      (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int)
    rw [Int.neg_mul]
  have qna (x y : QRat) : -(x + y) ≈q -x + -y := by
    unfold QRat.eqv
    change (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
           ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
    congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
  constructor
  · change z.re * w.re - z.im * w.im ≈q z.re * w.re - (-z.im) * (-w.im)
    exact QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.eqv_symm (qnn _ _))
  · change -(z.re * w.im + z.im * w.re) ≈q z.re * (-w.im) + (-z.im) * w.re
    exact QRat.eqv_trans (qna _ _) (QRat.eqv_add_congr (QRat.eqv_symm (qnr _ _)) (QRat.eqv_symm (qnl _ _)))

theorem conj_add_eqv (z w : QGauss) : (z + w).conj ≈g z.conj + w.conj := by
  refine ⟨QRat.eqv_refl _, ?_⟩
  unfold QRat.eqv
  change (-(z.im.num * (w.im.den : Int) + w.im.num * (z.im.den : Int))) * ((z.im.den * w.im.den : Nat) : Int) =
         ((-z.im.num) * (w.im.den : Int) + (-w.im.num) * (z.im.den : Int)) * ((z.im.den * w.im.den : Nat) : Int)
  congr 1; rw [Int.neg_mul, Int.neg_mul]; omega

theorem mul_conj_self_eqv (z : QGauss) : z * z.conj ≈g QGauss.ofQRat z.normSq := by
  constructor
  · change z.re * z.re - z.im * (-z.im) ≈q z.re * z.re + z.im * z.im
    have h : -(z.im * (-z.im)) ≈q z.im * z.im := by
      unfold QRat.eqv
      change (-(z.im.num * (-z.im.num))) * ((z.im.den * z.im.den : Nat) : Int) =
             (z.im.num * z.im.num) * ((z.im.den * z.im.den : Nat) : Int)
      rw [Int.mul_neg, Int.neg_neg]
    exact QRat.eqv_add_congr (QRat.eqv_refl _) h
  · change z.re * (-z.im) + z.im * z.re ≈q 0
    have h1 : z.re * (-z.im) ≈q -(z.re * z.im) := by
      unfold QRat.eqv
      change z.re.num * (-z.im.num) * ((z.re.den * z.im.den : Nat) : Int) =
             (-(z.re.num * z.im.num)) * ((z.re.den * z.im.den : Nat) : Int)
      rw [Int.mul_neg]
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 (QRat.mul_comm_eqv z.im z.re))
      (QRat.eqv_trans (QRat.add_comm_eqv _ _) (QRat.add_neg_eqv _))

theorem normSq_neg (z : QGauss) : (-z).normSq ≈q z.normSq := by
  have qnn (x : QRat) : (-x) * (-x) ≈q x * x := by
    unfold QRat.eqv; change (-x.num) * (-x.num) * ((x.den * x.den : Nat) : Int) =
      (x.num * x.num) * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul_neg]
  exact QRat.eqv_add_congr (qnn _) (qnn _)

theorem normSq_sub_comm (z w : QGauss) : (z - w).normSq ≈q (w - z).normSq := by
  have h : -(w - z) ≈g z - w := by
    have qs (x y : QRat) : -(y - x) ≈q x - y := by
      unfold QRat.eqv
      change (-(y.num * (x.den : Int) + (-x.num) * (y.den : Int))) * ((x.den * y.den : Nat) : Int) =
             (x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * ((y.den * x.den : Nat) : Int)
      rw [Nat.mul_comm x.den y.den]; congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
    exact ⟨qs _ _, qs _ _⟩
  exact QRat.eqv_trans (QGauss.normSq_congr (eqv_symm h)) (normSq_neg (w - z))

theorem normSq_sub_le (z w : QGauss) :
    (z - w).normSq ≤ QRat.ofNat 2 * z.normSq + QRat.ofNat 2 * w.normSq := by
  have h1 := QGauss.normSq_add_le z (-w)
  have h2 : QRat.ofNat 2 * (-w).normSq ≈q QRat.ofNat 2 * w.normSq :=
    QRat.eqv_mul_congr (QRat.eqv_refl _) (normSq_neg w)
  exact QRat.le_of_eqv_right (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm h2)) h1

theorem pow_add_eqv (z : QGauss) (a b : Nat) : z.pow (a + b) ≈g z.pow a * z.pow b := by
  induction b with
  | zero => exact eqv_symm (mul_one_eqv _)
  | succ b ih =>
    simp only [QGauss.pow]
    exact eqv_trans (eqv_mul_congr ih (eqv_refl z)) (mul_assoc_eqv _ _ _)

theorem pow_mul_eqv (z : QGauss) (a b : Nat) : z.pow (a * b) ≈g (z.pow a).pow b := by
  induction b with
  | zero => simp [QGauss.pow]; exact eqv_refl _
  | succ b ih =>
    rw [Nat.mul_succ]
    simp only [QGauss.pow]
    exact eqv_trans (pow_add_eqv z (a * b) a) (eqv_mul_congr ih (eqv_refl _))

theorem pow_conj_eqv (z : QGauss) (k : Nat) : (z.pow k).conj ≈g z.conj.pow k := by
  induction k with
  | zero =>
    constructor
    · exact QRat.eqv_refl _
    · change -(0 : QRat) ≈q (0 : QRat); unfold QRat.eqv; decide
  | succ k ih =>
    simp only [QGauss.pow]
    exact eqv_trans (conj_mul_eqv _ _) (eqv_mul_congr ih (eqv_refl _))

theorem pow_normSq_one {z : QGauss} (hz : z.normSq ≈q 1) (k : Nat) : (z.pow k).normSq ≈q 1 := by
  induction k with
  | zero => unfold QGauss.pow QGauss.one QGauss.normSq QRat.eqv; decide
  | succ k ih =>
    simp only [QGauss.pow]
    exact QRat.eqv_trans (QGauss.normSq_mul _ _)
      (QRat.eqv_trans (QRat.eqv_mul_congr ih hz) (QRat.mul_one_eqv 1))

theorem gsum_congr {n : Nat} {f g : Fin n → QGauss} (h : ∀ i, f i ≈g g i) :
    gsum f ≈g gsum g := by
  induction n with
  | zero => exact eqv_refl _
  | succ n ih => simp only [gsum]; exact eqv_add_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem gsum_add {n : Nat} (f g : Fin n → QGauss) :
    gsum (fun i => f i + g i) ≈g gsum f + gsum g :=
  ⟨by change (gsum (fun i => f i + g i)).re ≈q (gsum f).re + (gsum g).re
      rw [gsum_re, gsum_re, gsum_re]; exact qsum_add _ _,
   by change (gsum (fun i => f i + g i)).im ≈q (gsum f).im + (gsum g).im
      rw [gsum_im, gsum_im, gsum_im]; exact qsum_add _ _⟩

theorem gsum_sub {n : Nat} (f g : Fin n → QGauss) :
    gsum (fun i => f i - g i) ≈g gsum f - gsum g :=
  ⟨by change (gsum (fun i => f i - g i)).re ≈q (gsum f).re - (gsum g).re
      rw [gsum_re, gsum_re, gsum_re]; exact qsum_sub _ _,
   by change (gsum (fun i => f i - g i)).im ≈q (gsum f).im - (gsum g).im
      rw [gsum_im, gsum_im, gsum_im]; exact qsum_sub _ _⟩

theorem gsum_mul_left {n : Nat} (c : QGauss) (f : Fin n → QGauss) :
    gsum (fun i => c * f i) ≈g c * gsum f := by
  induction n with
  | zero => exact eqv_symm (mul_zero_eqv c)
  | succ n ih =>
    simp only [gsum]
    exact eqv_trans (eqv_add_congr (ih (fun i => f i.castSucc)) (eqv_refl _))
      (eqv_symm (mul_add_eqv c _ _))

theorem gsum_mul_right {n : Nat} (f : Fin n → QGauss) (c : QGauss) :
    gsum (fun i => f i * c) ≈g gsum f * c :=
  eqv_trans (gsum_congr (fun i => mul_comm_eqv (f i) c))
    (eqv_trans (gsum_mul_left c f) (mul_comm_eqv c (gsum f)))

theorem gsum_conj {n : Nat} (f : Fin n → QGauss) :
    (gsum f).conj ≈g gsum (fun i => (f i).conj) := by
  induction n with
  | zero =>
    constructor
    · exact QRat.eqv_refl _
    · change -(0 : QRat) ≈q (0 : QRat); unfold QRat.eqv; decide
  | succ n ih =>
    simp only [gsum]
    exact eqv_trans (conj_add_eqv _ _) (eqv_add_congr (ih (fun i => f i.castSucc)) (eqv_refl _))

theorem gsum_swap {m n : Nat} (f : Fin m → Fin n → QGauss) :
    gsum (fun i => gsum (fun j => f i j)) ≈g gsum (fun j => gsum (fun i => f i j)) := by
  constructor
  · rw [gsum_re, gsum_re]
    refine QRat.eqv_trans (qsum_congr (fun i => by rw [gsum_re]; exact QRat.eqv_refl _)) ?_
    refine QRat.eqv_trans (qsum_swap (fun i j => (f i j).re)) ?_
    exact qsum_congr (fun j => by rw [gsum_re]; exact QRat.eqv_refl _)
  · rw [gsum_im, gsum_im]
    refine QRat.eqv_trans (qsum_congr (fun i => by rw [gsum_im]; exact QRat.eqv_refl _)) ?_
    refine QRat.eqv_trans (qsum_swap (fun i j => (f i j).im)) ?_
    exact qsum_congr (fun j => by rw [gsum_im]; exact QRat.eqv_refl _)

theorem gsum_ofQRat {n : Nat} (f : Fin n → QRat) :
    gsum (fun i => QGauss.ofQRat (f i)) ≈g QGauss.ofQRat (qsum f) := by
  constructor
  · rw [gsum_re]; exact QRat.eqv_refl _
  · rw [gsum_im]; exact qsum_zero

/-- **Exact Complex Cauchy–Schwarz in `QGauss = ℚ[i]` (ZERO square roots!):**
    `|∑_{i < n} u_i * v_i|^2 ≤ (∑_{i < n} |u_i|^2) * (∑_{i < n} |v_i|^2)`. -/
theorem normSq_gsum_mul_le {n : Nat} (u v : Fin n → QGauss) :
    (gsum (fun i => u i * v i)).normSq ≤
    qsum (fun i => (u i).normSq) * qsum (fun i => (v i).normSq) := by
  -- Prove directly via `Re` and `Im` with `RatCore.qsum_cauchy_schwarz` on `Fin (2 * n)`?
  -- EVEN CLEANER: `|∑ u_i v_i|^2 = (∑ (a_i c_i - b_i d_i))^2 + (∑ (a_i d_i + b_i c_i))^2`
  -- and directly from `0 ≤ ∑_i ∑_j |u_i v_j.conj - u_j v_i.conj|^2`!
  -- Wait: prove the exact identity `|u_i|^2 |v_j|^2 + |u_j|^2 |v_i|^2 - |u_i v_j.conj - u_j v_i.conj|^2 = 2 Re((u_i v_i) (u_j v_j).conj)`!
  have hpt (x y : QGauss) :
      (x - y).normSq ≈q x.normSq + y.normSq - QRat.ofNat 2 * (x * y.conj).re := by
    -- `(x.re - y.re)^2 + (x.im - y.im)^2 = x.re^2 + x.im^2 + y.re^2 + y.im^2 - 2*(x.re*y.re + x.im*y.im)`!
    have h1 := QRat.sub_sq_eqv x.re y.re
    have h2 := QRat.sub_sq_eqv x.im y.im
    have hre : (x * y.conj).re ≈q x.re * y.re + x.im * y.im := by
      change x.re * y.re - x.im * (-y.im) ≈q x.re * y.re + x.im * y.im
      have h : -(x.im * (-y.im)) ≈q x.im * y.im := by
        unfold QRat.eqv
        change (-(x.im.num * (-y.im.num))) * ((x.im.den * y.im.den : Nat) : Int) =
               (x.im.num * y.im.num) * ((x.im.den * y.im.den : Nat) : Int)
        rw [Int.mul_neg, Int.neg_neg]
      exact QRat.eqv_add_congr (QRat.eqv_refl _) h
    have hmul2 : QRat.ofNat 2 * (x * y.conj).re ≈q
                 QRat.ofNat 2 * x.re * y.re + QRat.ofNat 2 * x.im * y.im := by
      refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hre) ?_
      refine QRat.eqv_trans (QRat.mul_add_eqv _ _ _) ?_
      exact QRat.eqv_add_congr (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
    have hneg_add (p q : QRat) : -(p + q) ≈q -p + -q := by
      unfold QRat.eqv
      change (-(p.num * (q.den : Int) + q.num * (p.den : Int))) * ((p.den * q.den : Nat) : Int) =
             ((-p.num) * (q.den : Int) + (-q.num) * (p.den : Int)) * ((p.den * q.den : Nat) : Int)
      congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
    have hrearr (A B C D E F : QRat) :
        (A + B + C) + (D + E + F) ≈q ((A + D) + (C + F)) + (B + E) := by
      have sw (P Q R S : QRat) : (P + Q) + (R + S) ≈q (P + R) + (Q + S) := by
        refine QRat.eqv_trans (QRat.add_assoc_eqv P Q (R + S)) ?_
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl P)
          (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv Q R S))
            (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv Q R) (QRat.eqv_refl S))
              (QRat.add_assoc_eqv R Q S)))) ?_
        exact QRat.eqv_symm (QRat.add_assoc_eqv P R (Q + S))
      refine QRat.eqv_trans (sw (A + B) C (D + E) F) ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (sw A B D E) (QRat.eqv_refl (C + F))) ?_
      refine QRat.eqv_trans (QRat.add_assoc_eqv (A + D) (B + E) (C + F)) ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_comm_eqv _ _)) ?_
      exact QRat.eqv_symm (QRat.add_assoc_eqv (A + D) (C + F) (B + E))
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 h2)
      (QRat.eqv_trans (hrearr _ _ _ _ _ _)
        (QRat.eqv_add_congr (QRat.eqv_refl _)
          (QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_neg_congr hmul2) (hneg_add _ _)))))
  -- Check `(u i * (v j).conj) * (u j * (v i).conj).conj ≈g (u i * v i) * (u j * v j).conj`!
  have hcross (i j : Fin n) :
      ((u i * (v j).conj) * (u j * (v i).conj).conj).re ≈q
      ((u i * v i) * (u j * v j).conj).re := by
    have hcc (z : QGauss) : z.conj.conj ≈g z := by
      refine ⟨QRat.eqv_refl _, ?_⟩
      unfold QRat.eqv; change (-(-z.im.num)) * (z.im.den : Int) = z.im.num * (z.im.den : Int)
      rw [Int.neg_neg]
    have h1 : (u j * (v i).conj).conj ≈g (u j).conj * v i :=
      eqv_trans (conj_mul_eqv _ _) (eqv_mul_congr (eqv_refl _) (hcc (v i)))
    have h2 : (u i * (v j).conj) * ((u j).conj * v i) ≈g (u i * v i) * ((u j).conj * (v j).conj) := by
      refine eqv_trans (mul_assoc_eqv (u i) (v j).conj ((u j).conj * v i)) ?_
      refine eqv_trans (eqv_mul_congr (eqv_refl (u i))
        (eqv_trans (eqv_symm (mul_assoc_eqv (v j).conj (u j).conj (v i)))
          (eqv_trans (mul_comm_eqv ((v j).conj * (u j).conj) (v i))
            (eqv_mul_congr (eqv_refl (v i)) (mul_comm_eqv (v j).conj (u j).conj))))) ?_
      exact eqv_symm (mul_assoc_eqv (u i) (v i) ((u j).conj * (v j).conj))
    have h3 : (u i * (v j).conj) * (u j * (v i).conj).conj ≈g (u i * v i) * (u j * v j).conj :=
      eqv_trans (eqv_mul_congr (eqv_refl _) h1)
        (eqv_trans h2 (eqv_mul_congr (eqv_refl _) (eqv_symm (conj_mul_eqv (u j) (v j)))))
    exact h3.1
  have hnn : (0 : QRat) ≤
      qsum (fun i => qsum (fun j => (u i * (v j).conj - u j * (v i).conj).normSq)) :=
    qsum_nonneg (fun i => qsum_nonneg (fun j => QGauss.normSq_nonneg _))
  let SU := qsum (fun i => (u i).normSq)
  let SV := qsum (fun i => (v i).normSq)
  let SUV := gsum (fun i => u i * v i)
  have hterm (i j : Fin n) :
      (u i * (v j).conj - u j * (v i).conj).normSq ≈q
      ((u i).normSq * (v j).normSq + (u j).normSq * (v i).normSq) -
      QRat.ofNat 2 * ((u i * v i) * (u j * v j).conj).re := by
    refine QRat.eqv_trans (hpt _ _) ?_
    have n1 : (u i * (v j).conj).normSq ≈q (u i).normSq * (v j).normSq :=
      QRat.eqv_trans (QGauss.normSq_mul _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QGauss.normSq_conj _))
    have n2 : (u j * (v i).conj).normSq ≈q (u j).normSq * (v i).normSq :=
      QRat.eqv_trans (QGauss.normSq_mul _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QGauss.normSq_conj _))
    exact QRat.eqv_sub_congr (QRat.eqv_add_congr n1 n2) (QRat.eqv_mul_congr (QRat.eqv_refl _) (hcross i j))
  -- Also `∑_i ∑_j Re((u_i v_i) * (u_j v_j).conj) = (SUV * SUV.conj).re = SUV.normSq`!
  have hsum_re :
      qsum (fun i => qsum (fun j => ((u i * v i) * (u j * v j).conj).re)) ≈q SUV.normSq := by
    have h1 : gsum (fun i => gsum (fun j => (u i * v i) * (u j * v j).conj)) ≈g SUV * SUV.conj := by
      refine eqv_trans (gsum_congr (fun i => gsum_mul_left (u i * v i) (fun j => (u j * v j).conj))) ?_
      exact eqv_trans (gsum_mul_right _ _) (eqv_mul_congr (eqv_refl _) (eqv_symm (gsum_conj _)))
    have h2 : (gsum (fun i => gsum (fun j => (u i * v i) * (u j * v j).conj))).re ≈q SUV.normSq :=
      QRat.eqv_trans h1.1 (mul_conj_self_eqv SUV).1
    rw [gsum_re] at h2
    exact QRat.eqv_trans (qsum_congr (fun i => by rw [← gsum_re]; exact QRat.eqv_refl _)) h2
  have hsum_eqv :
      qsum (fun i => qsum (fun j => (u i * (v j).conj - u j * (v i).conj).normSq)) ≈q
      (SU * SV + SU * SV) - QRat.ofNat 2 * SUV.normSq := by
    refine QRat.eqv_trans (qsum_congr (fun i => qsum_congr (fun j => hterm i j))) ?_
    refine QRat.eqv_trans (qsum_congr (fun i => qsum_sub _ _)) ?_
    refine QRat.eqv_trans (qsum_sub _ _) ?_
    refine QRat.eqv_sub_congr ?_ ?_
    · refine QRat.eqv_trans (qsum_congr (fun i => qsum_add _ _)) ?_
      refine QRat.eqv_trans (qsum_add _ _) ?_
      refine QRat.eqv_add_congr ?_ ?_
      · refine QRat.eqv_trans (qsum_congr (fun i => qsum_mul_left (u i).normSq (fun j => (v j).normSq))) ?_
        exact qsum_mul_right (fun i => (u i).normSq) SV
      · refine QRat.eqv_trans (qsum_swap (fun i j => (u j).normSq * (v i).normSq)) ?_
        refine QRat.eqv_trans (qsum_congr (fun j => qsum_mul_left (u j).normSq (fun i => (v i).normSq))) ?_
        exact qsum_mul_right (fun j => (u j).normSq) SV
    · refine QRat.eqv_trans (qsum_congr (fun i => qsum_mul_left (QRat.ofNat 2) _)) ?_
      refine QRat.eqv_trans (qsum_mul_left (QRat.ofNat 2) _) ?_
      exact QRat.eqv_mul_congr (QRat.eqv_refl _) hsum_re
  have hge : (0 : QRat) ≤ (SU * SV + SU * SV) - QRat.ofNat 2 * SUV.normSq :=
    QRat.le_trans hnn (QRat.le_of_eqv hsum_eqv)
  have h2le : QRat.ofNat 2 * SUV.normSq ≤ SU * SV + SU * SV := (QRat.sub_nonneg_iff _ _).mp hge
  have h2eq : SU * SV + SU * SV ≈q QRat.ofNat 2 * (SU * SV) := by
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv _))
      (QRat.eqv_symm (QRat.one_mul_eqv _))) ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 _)) ?_
    exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)
  have h2mul := QRat.le_trans h2le (QRat.le_of_eqv h2eq)
  have h2pos : (0 : QRat) < QRat.ofNat 2 := by rw [QRat.zero_lt_iff]; decide
  have hmul_inv := QRat.mul_le_mul_of_nonneg_left (QRat.le_of_lt (QRat.invPos_pos _ h2pos)) h2mul
  have hcanc (x : QRat) : QRat.invPos (QRat.ofNat 2) h2pos * (QRat.ofNat 2 * x) ≈q x :=
    QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.invPos_mul_eqv _ h2pos) (QRat.eqv_refl _))
        (QRat.one_mul_eqv x))
  exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm (hcanc _)))
    (QRat.le_trans hmul_inv (QRat.le_of_eqv (hcanc _)))

/-- Exact Lipschitz power bound on the unit circle:
    if `|w|^2 = 1`, then `|w^q - 1|^2 ≤ q^2 * |w - 1|^2`! -/
theorem unit_pow_sub_one_le {w : QGauss} (hw : w.normSq ≈q 1) (q : Nat) :
    (w.pow q - QGauss.one).normSq ≤ QRat.ofNat (q * q) * (w - QGauss.one).normSq := by
  -- Exact telescoping identity `w^q - 1 = (w - 1) * ∑_{j < q} w^j`!
  have htele : w.pow q - QGauss.one ≈g (w - QGauss.one) * gsum (fun j : Fin q => w.pow j.val) := by
    induction q with
    | zero =>
      simp only [QGauss.pow, gsum]
      exact eqv_trans (sub_self_eqv _) (eqv_symm (mul_zero_eqv _))
    | succ q ih =>
      simp only [QGauss.pow, gsum]
      have h1 : (w - QGauss.one) * (gsum (fun j : Fin q => w.pow j.val) + w.pow q) ≈g
                (w.pow q - QGauss.one) + (w.pow q * w - w.pow q) := by
        refine eqv_trans (mul_add_eqv _ _ _) ?_
        refine eqv_add_congr (eqv_symm ih) ?_
        refine eqv_trans (sub_mul_eqv w QGauss.one (w.pow q)) ?_
        exact eqv_sub_congr (mul_comm_eqv w (w.pow q)) (one_mul_eqv (w.pow q))
      -- `(A - 1) + (B - A) ≈g B - 1`!
      have h2 (A B : QGauss) : (A - QGauss.one) + (B - A) ≈g B - QGauss.one := by
        have qs (x y z : QRat) : (x - y) + (z - x) ≈q z - y := by
          have h := QRat.eqv_trans (QRat.add_assoc_eqv x (-y) (z + -x))
            (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl x)
              (QRat.eqv_trans (QRat.add_comm_eqv (-y) (z + -x))
                (QRat.add_assoc_eqv z (-x) (-y))))
              (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv x z (-x + -y)))
                (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv x z) (QRat.eqv_refl _))
                  (QRat.eqv_trans (QRat.add_assoc_eqv z x (-x + -y))
                    (QRat.eqv_add_congr (QRat.eqv_refl z)
                      (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv x (-x) (-y)))
                        (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_neg_eqv x) (QRat.eqv_refl _))
                          (QRat.zero_add_eqv (-y)))))))))
          exact h
        exact ⟨qs _ _ _, qs _ _ _⟩
      exact eqv_symm (eqv_trans h1 (h2 (w.pow q) (w.pow q * w)))
  have hsum_le : (gsum (fun j : Fin q => w.pow j.val)).normSq ≤ QRat.ofNat (q * q) := by
    have h1 := QGauss.normSq_gsum_le (fun j : Fin q => w.pow j.val)
    have h2 : qsum (fun j : Fin q => (w.pow j.val).normSq) ≈q QRat.ofNat q :=
      QRat.eqv_trans (qsum_congr (fun j => pow_normSq_one hw j.val))
        (QRat.eqv_trans (qsum_const 1) (QRat.mul_one_eqv _))
    exact QRat.le_trans h1 (QRat.le_of_eqv
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h2)
        (QRat.eqv_symm (QRat.ofNat_mul_eqv q q))))
  have hn := QRat.eqv_trans (QGauss.normSq_congr htele) (QGauss.normSq_mul _ _)
  exact QRat.le_of_eqv_left hn
    (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hsum_le)
      (QRat.le_of_eqv (QRat.mul_comm_eqv _ _)))

/-- Exact unit-circle squaring Lipschitz bound: `|u^2 - v^2|^2 ≤ 4 * |u - v|^2`! -/
theorem unit_sq_sub_le {u v : QGauss} (hu : u.normSq ≈q 1) (hv : v.normSq ≈q 1) :
    (u * u - v * v).normSq ≤ QRat.ofNat 4 * (u - v).normSq := by
  have hfac : u * u - v * v ≈g (u - v) * (u + v) := by
    refine eqv_symm (eqv_trans (sub_mul_eqv u v (u + v)) ?_)
    refine eqv_trans (eqv_sub_congr (mul_add_eqv u u v) (mul_add_eqv v u v)) ?_
    have hcancel (A B C D : QGauss) (hBC : B ≈g C) : (A + B) - (C + D) ≈g A - D := by
      have qcan (a b c d : QRat) (hbc : b ≈q c) : (a + b) - (c + d) ≈q a - d := by
        have hna : -(c + d) ≈q -c + -d := by
          unfold QRat.eqv
          change (-(c.num * (d.den : Int) + d.num * (c.den : Int))) * ((c.den * d.den : Nat) : Int) =
                 ((-c.num) * (d.den : Int) + (-d.num) * (c.den : Int)) * ((c.den * d.den : Nat) : Int)
          congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) hna) ?_
        refine QRat.eqv_trans (QRat.add_assoc_eqv a b (-c + -d)) ?_
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl a)
          (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv b (-c) (-d)))
            (QRat.eqv_trans (QRat.eqv_add_congr
              (QRat.eqv_trans (QRat.eqv_add_congr hbc (QRat.eqv_refl _)) (QRat.add_neg_eqv c))
              (QRat.eqv_refl _))
              (QRat.zero_add_eqv (-d))))) (QRat.eqv_refl _)
      exact ⟨qcan _ _ _ _ hBC.1, qcan _ _ _ _ hBC.2⟩
    exact hcancel (u * u) (u * v) (v * u) (v * v) (mul_comm_eqv u v)
  have hsum_le : (u + v).normSq ≤ QRat.ofNat 4 := by
    have h1 := QGauss.normSq_add_le u v
    have h2 : QRat.ofNat 2 * u.normSq + QRat.ofNat 2 * v.normSq ≈q QRat.ofNat 4 := by
      have ha : QRat.ofNat 2 * u.normSq ≈q QRat.ofNat 2 :=
        QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hu) (QRat.mul_one_eqv _)
      have hb : QRat.ofNat 2 * v.normSq ≈q QRat.ofNat 2 :=
        QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hv) (QRat.mul_one_eqv _)
      exact QRat.eqv_trans (QRat.eqv_add_congr ha hb) (QRat.eqv_symm (QRat.ofNat_add_eqv 2 2))
    exact QRat.le_trans h1 (QRat.le_of_eqv h2)
  exact QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_congr hfac) (QGauss.normSq_mul _ _))
    (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hsum_le)
      (QRat.le_of_eqv (QRat.mul_comm_eqv _ _)))

theorem unit_pow2_sub_le {u v : QGauss} (hu : u.normSq ≈q 1) (hv : v.normSq ≈q 1) (k : Nat) :
    (u.pow (2 ^ k) - v.pow (2 ^ k)).normSq ≤ QRat.ofNat (4 ^ k) * (u - v).normSq := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, QGauss.pow]
    have h1 := one_mul_eqv u; have h2 := one_mul_eqv v
    exact QRat.le_of_eqv (QRat.eqv_trans (QGauss.normSq_congr (eqv_sub_congr h1 h2))
      (QRat.eqv_symm (QRat.one_mul_eqv _)))
  | succ k ih =>
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hu2 : u.pow (2 ^ (k + 1)) ≈g u.pow (2 ^ k) * u.pow (2 ^ k) := by
      rw [h2k]; exact pow_add_eqv u (2 ^ k) (2 ^ k)
    have hv2 : v.pow (2 ^ (k + 1)) ≈g v.pow (2 ^ k) * v.pow (2 ^ k) := by
      rw [h2k]; exact pow_add_eqv v (2 ^ k) (2 ^ k)
    have hstep := unit_sq_sub_le (pow_normSq_one hu (2 ^ k)) (pow_normSq_one hv (2 ^ k))
    have hmul := QRat.mul_le_mul_of_nonneg_left (by rw [QRat.zero_le_iff]; decide : (0 : QRat) ≤ QRat.ofNat 4) ih
    have h4pow : QRat.ofNat 4 * (QRat.ofNat (4 ^ k) * (u - v).normSq) ≈q
                 QRat.ofNat (4 ^ (k + 1)) * (u - v).normSq := by
      refine QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)) ?_
      refine QRat.eqv_mul_congr ?_ (QRat.eqv_refl _)
      rw [Nat.pow_succ, Nat.mul_comm]
      exact QRat.eqv_symm (QRat.ofNat_mul_eqv 4 (4 ^ k))
    exact QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr hu2 hv2))
      (QRat.le_trans hstep (QRat.le_trans hmul (QRat.le_of_eqv h4pow)))

/-! ### Exact Stereographic Parameterization of the Unit Circle in `QGauss = ℚ[i]` -/

theorem one_add_sq_pos (s : QRat) : (0 : QRat) < (1 : QRat) + s * s := by
  have h1 : (0 : QRat) < (1 : QRat) := by rw [QRat.zero_lt_iff]; decide
  have h2 : (0 : QRat) ≤ s * s := QRat.sq_nonneg s
  have h3 := QRat.add_lt_add_of_le_of_lt h2 h1
  exact QRat.lt_of_lt_of_le (by
    have hz : (0 : QRat) + 0 ≈q 0 := QRat.add_zero_eqv 0
    have hlt := QRat.lt_of_le_of_lt (QRat.le_of_eqv (QRat.eqv_symm hz)) h3
    exact hlt) (QRat.le_of_eqv (QRat.add_comm_eqv _ _))

/-- Exact rational unit-circle point `stereoPt s = ((1 - s^2)/(1 + s^2), 2s/(1 + s^2)) ∈ ℚ[i]`. -/
def stereoPt (s : QRat) : QGauss :=
  ⟨QRat.divPos ((1 : QRat) - s * s) ((1 : QRat) + s * s) (one_add_sq_pos s),
   QRat.divPos (QRat.ofNat 2 * s) ((1 : QRat) + s * s) (one_add_sq_pos s)⟩

/-- Helper: clear positive denominator on `QRat.divPos` inside `eqv`:
    if `a * d ≈q b` (with `d > 0`), then `divPos b d ≈q a`! -/
theorem divPos_eqv_of_mul {a b d : QRat} (hd : (0 : QRat) < d) (h : b ≈q a * d) :
    QRat.divPos b d hd ≈q a := by
  have h1 := QRat.eqv_mul_congr h (QRat.eqv_refl (QRat.invPos d hd))
  refine QRat.eqv_trans h1 ?_
  exact QRat.eqv_trans (QRat.mul_assoc_eqv a d (QRat.invPos d hd))
    (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl a) (QRat.mul_invPos_eqv d hd))
      (QRat.mul_one_eqv a))

theorem stereoPt_normSq (s : QRat) : (stereoPt s).normSq ≈q 1 := by
  let D := (1 : QRat) + s * s
  have hD := one_add_sq_pos s
  have hD2 : (0 : QRat) < D * D := QRat.mul_pos hD hD
  -- Multiply both sides by `D * D` and verify `((1 - s^2)^2 + (2s)^2) = (1 + s^2)^2`!
  have hmul : (stereoPt s).normSq * (D * D) ≈q ((1 : QRat) - s * s) * ((1 : QRat) - s * s) +
      (QRat.ofNat 2 * s) * (QRat.ofNat 2 * s) := by
    have hre : (stereoPt s).re * D ≈q (1 : QRat) - s * s := QRat.divPos_mul_eqv _ D hD
    have him : (stereoPt s).im * D ≈q QRat.ofNat 2 * s := QRat.divPos_mul_eqv _ D hD
    have h1 : ((stereoPt s).re * (stereoPt s).re) * (D * D) ≈q ((stereoPt s).re * D) * ((stereoPt s).re * D) := by
      unfold QRat.eqv; change (((stereoPt s).re.num * (stereoPt s).re.num * (D.num * D.num)) *
        ((((stereoPt s).re.den * D.den) * ((stereoPt s).re.den * D.den) : Nat) : Int)) =
        (((stereoPt s).re.num * D.num * ((stereoPt s).re.num * D.num)) *
        ((((stereoPt s).re.den * (stereoPt s).re.den) * (D.den * D.den) : Nat) : Int))
      simp only [Int.natCast_mul]; ac_rfl
    have h2 : ((stereoPt s).im * (stereoPt s).im) * (D * D) ≈q ((stereoPt s).im * D) * ((stereoPt s).im * D) := by
      unfold QRat.eqv; change (((stereoPt s).im.num * (stereoPt s).im.num * (D.num * D.num)) *
        ((((stereoPt s).im.den * D.den) * ((stereoPt s).im.den * D.den) : Nat) : Int)) =
        (((stereoPt s).im.num * D.num * ((stereoPt s).im.num * D.num)) *
        ((((stereoPt s).im.den * (stereoPt s).im.den) * (D.den * D.den) : Nat) : Int))
      simp only [Int.natCast_mul]; ac_rfl
    exact QRat.eqv_trans (QRat.add_mul_eqv _ _ _)
      (QRat.eqv_add_congr (QRat.eqv_trans h1 (QRat.eqv_mul_congr hre hre))
        (QRat.eqv_trans h2 (QRat.eqv_mul_congr him him)))
  have hid : ((1 : QRat) - s * s) * ((1 : QRat) - s * s) + (QRat.ofNat 2 * s) * (QRat.ofNat 2 * s) ≈q D * D := by
    -- Clear `s.den` directly in `Int`!
    unfold QRat.eqv
    let a := s.num; let d : Int := s.den
    change (((1 * (s.den * s.den : Nat) + -(a * a) * 1) * (1 * (s.den * s.den : Nat) + -(a * a) * 1)) *
            ((1 * s.den * (1 * s.den) : Nat) : Int) +
            ((2 * a) * (2 * a)) * ((1 * (s.den * s.den) * (1 * (s.den * s.den)) : Nat) : Int)) *
           ((1 * (s.den * s.den) * (1 * (s.den * s.den)) : Nat) : Int) =
           ((1 * (s.den * s.den : Nat) + (a * a) * 1) * (1 * (s.den * s.den : Nat) + (a * a) * 1)) *
           (((1 * (s.den * s.den) * (1 * (s.den * s.den))) * (1 * s.den * (1 * s.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.one_mul, Int.mul_one]
    grind
  have htot := QRat.eqv_trans hmul hid
  have hfin := QRat.eqv_mul_congr htot (QRat.eqv_refl (QRat.invPos (D * D) hD2))
  refine QRat.eqv_trans (QRat.eqv_symm (QRat.mul_one_eqv _)) ?_
  refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (QRat.mul_invPos_eqv (D * D) hD2))) ?_
  refine QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)) ?_
  exact QRat.eqv_trans hfin (QRat.mul_invPos_eqv (D * D) hD2)

/-- Exact chord distance on the stereographic circle:
    `|(stereoPt s1) - (stereoPt s2)|^2 ≤ 4 * (s1 - s2)^2` for ALL `s1, s2 : QRat`! -/
theorem stereoPt_sub_normSq_le (s1 s2 : QRat) :
    (stereoPt s1 - stereoPt s2).normSq ≤ QRat.ofNat 4 * ((s1 - s2) * (s1 - s2)) := by
  let D1 := (1 : QRat) + s1 * s1
  let D2 := (1 : QRat) + s2 * s2
  have hD1 := one_add_sq_pos s1
  have hD2 := one_add_sq_pos s2
  have hD1_ge1 : (1 : QRat) ≤ D1 := by
    have h := QRat.add_le_add (QRat.le_refl (1 : QRat)) (QRat.sq_nonneg s1)
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv 1)) h
  have hD2_ge1 : (1 : QRat) ≤ D2 := by
    have h := QRat.add_le_add (QRat.le_refl (1 : QRat)) (QRat.sq_nonneg s2)
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv 1)) h
  have hD12_ge1 : (1 : QRat) ≤ D1 * D2 :=
    QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm (QRat.mul_one_eqv 1)))
      (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (by rw [QRat.zero_le_iff]; decide) hD2_ge1)
        (QRat.mul_le_mul_of_nonneg_right (QRat.le_of_lt hD2) hD1_ge1))
  -- Exact identity: `|stereoPt s1 - stereoPt s2|^2 * (D1 * D2) = 4 * (s1 - s2)^2`!
  have hid : (stereoPt s1 - stereoPt s2).normSq * (D1 * D2) ≈q
             QRat.ofNat 4 * ((s1 - s2) * (s1 - s2)) := by
    have hD12_pos : (0 : QRat) < D1 * D2 := QRat.mul_pos hD1 hD2
    have hre1 := QRat.divPos_mul_eqv ((1 : QRat) - s1 * s1) D1 hD1
    have hre2 := QRat.divPos_mul_eqv ((1 : QRat) - s2 * s2) D2 hD2
    have him1 := QRat.divPos_mul_eqv (QRat.ofNat 2 * s1) D1 hD1
    have him2 := QRat.divPos_mul_eqv (QRat.ofNat 2 * s2) D2 hD2
    -- Multiply `stereoPt s1 - stereoPt s2` by `D1 * D2`:
    have hR : ((stereoPt s1).re - (stereoPt s2).re) * (D1 * D2) ≈q
              ((1 : QRat) - s1 * s1) * D2 - ((1 : QRat) - s2 * s2) * D1 := by
      refine QRat.eqv_trans (QRat.add_mul_eqv _ _ _) ?_
      refine QRat.eqv_add_congr ?_ ?_
      · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ D1 D2)) (QRat.eqv_mul_congr hre1 (QRat.eqv_refl D2))
      · have hneg (x y : QRat) : (-x) * y ≈q -(x * y) := by
          unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
            (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int); rw [Int.neg_mul]
        refine QRat.eqv_trans (hneg _ _) (QRat.eqv_neg_congr ?_)
        refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_comm_eqv D1 D2)) ?_
        exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ D2 D1)) (QRat.eqv_mul_congr hre2 (QRat.eqv_refl D1))
    have hI : ((stereoPt s1).im - (stereoPt s2).im) * (D1 * D2) ≈q
              (QRat.ofNat 2 * s1) * D2 - (QRat.ofNat 2 * s2) * D1 := by
      refine QRat.eqv_trans (QRat.add_mul_eqv _ _ _) ?_
      refine QRat.eqv_add_congr ?_ ?_
      · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ D1 D2)) (QRat.eqv_mul_congr him1 (QRat.eqv_refl D2))
      · have hneg (x y : QRat) : (-x) * y ≈q -(x * y) := by
          unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
            (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int); rw [Int.neg_mul]
        refine QRat.eqv_trans (hneg _ _) (QRat.eqv_neg_congr ?_)
        refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_comm_eqv D1 D2)) ?_
        exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ D2 D1)) (QRat.eqv_mul_congr him2 (QRat.eqv_refl D1))
    -- Prove the polynomial identity `(R^2 + I^2) = 4 * (s1 - s2)^2 * D1 * D2` directly in `Int`!
    let R := ((1 : QRat) - s1 * s1) * D2 - ((1 : QRat) - s2 * s2) * D1
    let I := (QRat.ofNat 2 * s1) * D2 - (QRat.ofNat 2 * s2) * D1
    have hRI : R * R + I * I ≈q (QRat.ofNat 4 * ((s1 - s2) * (s1 - s2))) * (D1 * D2) := by
      -- Express `R, I, s1 - s2, D1, D2` with common denominator `d1^2 * d2^2` via `a1 = s1.num, d1 = s1.den`, `a2 = s2.num, d2 = s2.den`!
      have hR_simp : R ≈q QRat.ofNat 2 * (s2 * s2 - s1 * s1) := by
        unfold R D1 D2 QRat.eqv
        change (((1 * (s1.den * s1.den : Nat) + -(s1.num * s1.num) * 1) * (1 * (s2.den * s2.den : Nat) + s2.num * s2.num * 1)) *
                ((1 * (s2.den * s2.den) * (1 * (s1.den * s1.den)) : Nat) : Int) +
                (-((1 * (s2.den * s2.den : Nat) + -(s2.num * s2.num) * 1) * (1 * (s1.den * s1.den : Nat) + s1.num * s1.num * 1))) *
                ((1 * (s1.den * s1.den) * (1 * (s2.den * s2.den)) : Nat) : Int)) *
               ((1 * ((s2.den * s2.den) * (s1.den * s1.den)) : Nat) : Int) =
               (2 * (s2.num * s2.num * (s1.den * s1.den : Nat) + -(s1.num * s1.num) * (s2.den * s2.den : Nat))) *
               ((((1 * (s1.den * s1.den)) * (1 * (s2.den * s2.den))) * ((1 * (s2.den * s2.den)) * (1 * (s1.den * s1.den))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.one_mul, Int.mul_one]
        generalize s1.num = a; generalize s2.num = b
        generalize (s1.den : Int) = d1; generalize (s2.den : Int) = d2
        grind
      have hI_simp : I ≈q QRat.ofNat 2 * ((s1 - s2) * ((1 : QRat) - s1 * s2)) := by
        unfold I D1 D2 QRat.eqv
        change ((2 * s1.num * (1 * (s2.den * s2.den : Nat) + s2.num * s2.num * 1)) *
                ((1 * s2.den * (1 * (s1.den * s1.den)) : Nat) : Int) +
                (-(2 * s2.num * (1 * (s1.den * s1.den : Nat) + s1.num * s1.num * 1))) *
                ((1 * s1.den * (1 * (s2.den * s2.den)) : Nat) : Int)) *
               ((1 * ((s1.den * s2.den) * (1 * (s1.den * s2.den))) : Nat) : Int) =
               (2 * ((s1.num * (s2.den : Int) + (-s2.num) * (s1.den : Int)) *
                     (1 * (s1.den * s2.den : Nat) + -(s1.num * s2.num) * 1))) *
               ((((1 * s1.den) * (1 * (s2.den * s2.den))) * ((1 * s2.den) * (1 * (s1.den * s1.den))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
        generalize s1.num = a; generalize s2.num = b
        generalize (s1.den : Int) = d1; generalize (s2.den : Int) = d2
        have h1 : 2 * a * (d2 * d2 + b * b) * (d2 * (d1 * d1)) +
                  -(2 * b * (d1 * d1 + a * a)) * (d1 * (d2 * d2)) =
                  2 * ((a * d2 + -b * d1) * (d1 * d2 + -(a * b))) * (d1 * d2) := by grind
        rw [h1]; ac_rfl
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_mul_congr hR_simp hR_simp)
        (QRat.eqv_mul_congr hI_simp hI_simp)) ?_
      -- Now verify `4*(s2^2 - s1^2)^2 + 4*(s1 - s2)^2*(1 - s1*s2)^2 = 4*(s1 - s2)^2*(1+s1^2)*(1+s2^2)`!
      unfold D1 D2 QRat.eqv
      change (((2 * (s2.num * s2.num * (s1.den * s1.den : Nat) + -(s1.num * s1.num) * (s2.den * s2.den : Nat))) *
               (2 * (s2.num * s2.num * (s1.den * s1.den : Nat) + -(s1.num * s1.num) * (s2.den * s2.den : Nat)))) *
              (((1 * ((s1.den * s2.den) * (1 * (s1.den * s2.den)))) *
                (1 * ((s1.den * s2.den) * (1 * (s1.den * s2.den)))) : Nat) : Int) +
              ((2 * ((s1.num * (s2.den : Int) + (-s2.num) * (s1.den : Int)) *
                     (1 * (s1.den * s2.den : Nat) + -(s1.num * s2.num) * 1))) *
               (2 * ((s1.num * (s2.den : Int) + (-s2.num) * (s1.den : Int)) *
                     (1 * (s1.den * s2.den : Nat) + -(s1.num * s2.num) * 1)))) *
              (((1 * ((s2.den * s2.den) * (s1.den * s1.den))) *
                (1 * ((s2.den * s2.den) * (s1.den * s1.den))) : Nat) : Int)) *
             (((1 * ((s1.den * s2.den) * (s1.den * s2.den))) *
               ((1 * (s1.den * s1.den)) * (1 * (s2.den * s2.den))) : Nat) : Int) =
             ((4 * ((s1.num * (s2.den : Int) + (-s2.num) * (s1.den : Int)) *
                    (s1.num * (s2.den : Int) + (-s2.num) * (s1.den : Int)))) *
              ((1 * (s1.den * s1.den : Nat) + s1.num * s1.num * 1) *
               (1 * (s2.den * s2.den : Nat) + s2.num * s2.num * 1))) *
             ((((1 * ((s2.den * s2.den) * (s1.den * s1.den))) *
                (1 * ((s2.den * s2.den) * (s1.den * s1.den)))) *
               ((1 * ((s1.den * s2.den) * (1 * (s1.den * s2.den)))) *
                (1 * ((s1.den * s2.den) * (1 * (s1.den * s2.den))))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
      generalize s1.num = a; generalize s2.num = b
      generalize (s1.den : Int) = d1; generalize (s2.den : Int) = d2
      -- Note every denominator factor is just a power of `(d1 * d2)`!
      have hcommon : d1 * d2 * (d1 * d2) = d2 * d2 * (d1 * d1) := by ac_rfl
      have hbf : (2 * (b * b * (d1 * d1) + -(a * a) * (d2 * d2))) * (2 * (b * b * (d1 * d1) + -(a * a) * (d2 * d2))) +
                 (2 * ((a * d2 + -b * d1) * (d1 * d2 + -(a * b)))) * (2 * ((a * d2 + -b * d1) * (d1 * d2 + -(a * b)))) =
                 4 * ((a * d2 + -b * d1) * (a * d2 + -b * d1)) * ((d1 * d1 + a * a) * (d2 * d2 + b * b)) := by
        grind
      simp only [hcommon]
      rw [← Int.add_mul, hbf]; ac_rfl
    -- Now divide `|stereoPt s1 - stereoPt s2|^2 * (D1 * D2)^2 = R^2 + I^2 = 4*(s1 - s2)^2 * (D1 * D2)` by `D1 * D2`!
    have hsq : (stereoPt s1 - stereoPt s2).normSq * ((D1 * D2) * (D1 * D2)) ≈q R * R + I * I := by
      have hsq1 (x y : QRat) : (x * x) * (y * y) ≈q (x * y) * (x * y) := by
        unfold QRat.eqv; change (x.num * x.num * (y.num * y.num)) * (((x.den * y.den) * (x.den * y.den) : Nat) : Int) =
          (x.num * y.num * (x.num * y.num)) * (((x.den * x.den) * (y.den * y.den) : Nat) : Int)
        simp only [Int.natCast_mul]; ac_rfl
      exact QRat.eqv_trans (QRat.add_mul_eqv _ _ _)
        (QRat.eqv_add_congr (QRat.eqv_trans (hsq1 _ _) (QRat.eqv_mul_congr hR hR))
          (QRat.eqv_trans (hsq1 _ _) (QRat.eqv_mul_congr hI hI)))
    have hboth := QRat.eqv_trans (QRat.mul_assoc_eqv _ (D1 * D2) (D1 * D2))
      (QRat.eqv_trans hsq hRI)
    -- Cancel `(D1 * D2) > 0`!
    have hinv := QRat.mul_invPos_eqv (D1 * D2) hD12_pos
    have hmul := QRat.eqv_mul_congr hboth (QRat.eqv_refl (QRat.invPos (D1 * D2) hD12_pos))
    have hcanc (X : QRat) : (X * (D1 * D2)) * QRat.invPos (D1 * D2) hD12_pos ≈q X :=
      QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _)
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl X) hinv) (QRat.mul_one_eqv X))
    exact QRat.eqv_trans (QRat.eqv_symm (hcanc _)) (QRat.eqv_trans hmul (hcanc _))
  -- Since `1 ≤ D1 * D2` and `0 ≤ normSq`, `normSq ≤ normSq * (D1 * D2) ≈q 4 * (s1 - s2)^2`!
  have h1 : (stereoPt s1 - stereoPt s2).normSq ≤ (stereoPt s1 - stereoPt s2).normSq * (D1 * D2) :=
    QRat.le_of_eqv_left (QRat.eqv_symm (QRat.mul_one_eqv _))
      (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hD12_ge1)
  exact QRat.le_trans h1 (QRat.le_of_eqv hid)

/-- Exact stereographic squaring identity: for `t^2 < 1`, `(stereoPt t)^2 ≈g stereoPt (2t / (1 - t^2))`! -/
theorem stereoPt_sq_eqv (t : QRat) (ht : (0 : QRat) < (1 : QRat) - t * t) :
    stereoPt t * stereoPt t ≈g stereoPt (QRat.divPos (QRat.ofNat 2 * t) ((1 : QRat) - t * t) ht) := by
  let u := QRat.divPos (QRat.ofNat 2 * t) ((1 : QRat) - t * t) ht
  let A := (1 : QRat) - t * t
  let B := (1 : QRat) + t * t
  have hB := one_add_sq_pos t
  have hU := one_add_sq_pos u
  have huA : u * A ≈q QRat.ofNat 2 * t := QRat.divPos_mul_eqv _ A ht
  -- Key identity: `(1 + u^2) * A^2 ≈q B^2`, `(1 - u^2) * A^2 ≈q A^2 - (2t)^2`, `2u * A^2 ≈q 2 * (2t) * A`!
  have hsq1 (x y : QRat) : (x * x) * (y * y) ≈q (x * y) * (x * y) := by
    unfold QRat.eqv; change (x.num * x.num * (y.num * y.num)) * (((x.den * y.den) * (x.den * y.den) : Nat) : Int) =
      (x.num * y.num * (x.num * y.num)) * (((x.den * x.den) * (y.den * y.den) : Nat) : Int)
    simp only [Int.natCast_mul]; ac_rfl
  have hu2A2 : (u * u) * (A * A) ≈q (QRat.ofNat 2 * t) * (QRat.ofNat 2 * t) :=
    QRat.eqv_trans (hsq1 u A) (QRat.eqv_mul_congr huA huA)
  have h1pu2 : ((1 : QRat) + u * u) * (A * A) ≈q B * B := by
    refine QRat.eqv_trans (QRat.add_mul_eqv 1 (u * u) (A * A)) ?_
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.one_mul_eqv _) hu2A2) ?_
    unfold A B QRat.eqv
    change ((1 * (t.den * t.den : Nat) + -(t.num * t.num) * 1) * (1 * (t.den * t.den : Nat) + -(t.num * t.num) * 1) *
            ((1 * t.den * (1 * t.den) : Nat) : Int) +
            (2 * t.num * (2 * t.num)) * ((1 * (t.den * t.den) * (1 * (t.den * t.den)) : Nat) : Int)) *
           ((1 * (t.den * t.den) * (1 * (t.den * t.den)) : Nat) : Int) =
           ((1 * (t.den * t.den : Nat) + t.num * t.num * 1) * (1 * (t.den * t.den : Nat) + t.num * t.num * 1)) *
           (((1 * (t.den * t.den) * (1 * (t.den * t.den))) * (1 * t.den * (1 * t.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.one_mul, Int.mul_one]
    grind
  have h1mu2 : ((1 : QRat) - u * u) * (A * A) ≈q A * A - (QRat.ofNat 2 * t) * (QRat.ofNat 2 * t) := by
    have hneg (x y : QRat) : (-x) * y ≈q -(x * y) := by
      unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
        (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int); rw [Int.neg_mul]
    exact QRat.eqv_trans (QRat.add_mul_eqv 1 (-(u * u)) (A * A))
      (QRat.eqv_add_congr (QRat.one_mul_eqv _) (QRat.eqv_trans (hneg _ _) (QRat.eqv_neg_congr hu2A2)))
  have h2uA2 : (QRat.ofNat 2 * u) * (A * A) ≈q QRat.ofNat 2 * (A * (QRat.ofNat 2 * t)) := by
    refine QRat.eqv_trans (QRat.mul_assoc_eqv _ u (A * A)) ?_
    refine QRat.eqv_mul_congr (QRat.eqv_refl _) ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv u A A)) ?_
    exact QRat.eqv_trans (QRat.eqv_mul_congr huA (QRat.eqv_refl A)) (QRat.mul_comm_eqv _ A)
  have hA2_pos : (0 : QRat) < A * A := QRat.mul_pos ht ht
  have hB2_pos : (0 : QRat) < B * B := QRat.mul_pos hB hB
  -- Helper: to prove `x ≈q divPos num den hden`, it suffices that `(x * B^2) ≈q num * A^2` when `den * A^2 ≈q B^2`!
  have hdiv_match (x num : QRat) (h : x * (B * B) ≈q num * (A * A)) :
      x ≈q QRat.divPos num ((1 : QRat) + u * u) hU := by
    apply QRat.eqv_symm
    apply divPos_eqv_of_mul hU
    -- Want `num ≈q x * (1 + u^2)`: multiply both sides by `A^2 > 0`!
    have h1 : num * (A * A) ≈q (x * ((1 : QRat) + u * u)) * (A * A) :=
      QRat.eqv_trans (QRat.eqv_symm h)
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl x) (QRat.eqv_symm h1pu2))
          (QRat.eqv_symm (QRat.mul_assoc_eqv x _ _)))
    have hmul := QRat.eqv_mul_congr h1 (QRat.eqv_refl (QRat.invPos (A * A) hA2_pos))
    have hcanc (Y : QRat) : (Y * (A * A)) * QRat.invPos (A * A) hA2_pos ≈q Y :=
      QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _)
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl Y) (QRat.mul_invPos_eqv _ hA2_pos))
          (QRat.mul_one_eqv Y))
    exact QRat.eqv_trans (QRat.eqv_symm (hcanc _)) (QRat.eqv_trans hmul (hcanc _))
  have hreB := QRat.divPos_mul_eqv A B hB
  have himB := QRat.divPos_mul_eqv (QRat.ofNat 2 * t) B hB
  constructor
  · apply hdiv_match
    refine QRat.eqv_trans ?_ (QRat.eqv_symm h1mu2)
    have hneg (x y : QRat) : (-x) * y ≈q -(x * y) := by
      unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
        (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int); rw [Int.neg_mul]
    exact QRat.eqv_trans (QRat.add_mul_eqv _ _ _)
      (QRat.eqv_add_congr (QRat.eqv_trans (hsq1 _ _) (QRat.eqv_mul_congr hreB hreB))
        (QRat.eqv_trans (hneg _ _) (QRat.eqv_neg_congr (QRat.eqv_trans (hsq1 _ _) (QRat.eqv_mul_congr himB himB)))))
  · apply hdiv_match
    refine QRat.eqv_trans ?_ (QRat.eqv_symm h2uA2)
    have hprod : ((stereoPt t).re * (stereoPt t).im) * (B * B) ≈q A * (QRat.ofNat 2 * t) := by
      have hp (x y z : QRat) : (x * y) * (z * z) ≈q (x * z) * (y * z) := by
        unfold QRat.eqv; change (x.num * y.num * (z.num * z.num)) * (((x.den * z.den) * (y.den * z.den) : Nat) : Int) =
          (x.num * z.num * (y.num * z.num)) * (((x.den * y.den) * (z.den * z.den) : Nat) : Int)
        simp only [Int.natCast_mul]; ac_rfl
      exact QRat.eqv_trans (hp _ _ _) (QRat.eqv_mul_congr hreB himB)
    have hprod2 : ((stereoPt t).im * (stereoPt t).re) * (B * B) ≈q A * (QRat.ofNat 2 * t) :=
      QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _)) hprod
    refine QRat.eqv_trans (QRat.add_mul_eqv _ _ _) ?_
    refine QRat.eqv_trans (QRat.eqv_add_congr hprod hprod2) ?_
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv _))
      (QRat.eqv_symm (QRat.one_mul_eqv _))) ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 _)) ?_
    exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)

/-- **Exact Stereographic Half-Angle Step:**
    Given `0 < s ≤ 1` and precision `P ≥ 1`, constructs `t` with `0 < t ≤ s / 2` and
    `|(stereoPt t)^2 - stereoPt s|^2 ≤ 4 / P^2`! -/
theorem stereoHalfAngle (s : QRat) (hs0 : (0 : QRat) < s) (hs1 : s ≤ (1 : QRat))
    (P : Nat) (hP : 0 < P) :
    ∃ t : QRat, (0 : QRat) < t ∧ QRat.ofNat 2 * t ≤ s ∧
      (stereoPt t * stereoPt t - stereoPt s).normSq ≤
        QRat.mkFrac 4 (P * P) (Nat.mul_pos hP hP) := by
  have h1ps2_nn : (0 : QRat) ≤ (1 : QRat) + s * s := QRat.le_of_lt (one_add_sq_pos s)
  rcases exists_qrat_sqrt_approx ((1 : QRat) + s * s) h1ps2_nn P hP with ⟨r0, hr0_nn, hr0_le, hr0_gap⟩
  let r : QRat := if (1 : Int) * (r0.den : Int) ≤ r0.num * 1 then r0 else 1
  have hr_ge1 : (1 : QRat) ≤ r := by
    dsimp only [r]
    split
    · assumption
    · exact QRat.le_refl 1
  have hr_sq_le : r * r ≤ (1 : QRat) + s * s := by
    dsimp only [r]; split
    · exact hr0_le
    · have h1 := QRat.add_le_add (QRat.le_refl (1 : QRat)) (QRat.sq_nonneg s)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.eqv_trans (QRat.mul_one_eqv 1) (QRat.eqv_symm (QRat.add_zero_eqv 1)))) h1
  have hr_gap : ((1 : QRat) + s * s) - r * r ≤ QRat.mkFrac 1 P hP := by
    dsimp only [r]; split
    · exact hr0_gap
    · next hlt =>
      have hr0_le1 : r0 ≤ 1 := by
        change r0.num * 1 ≤ (1 : Int) * (r0.den : Int); omega
      have hr0_sq_le1 : r0 * r0 ≤ (1 : QRat) * 1 :=
        QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hr0_nn hr0_le1)
          (QRat.mul_le_mul_of_nonneg_right (qrat_ofNat_nonneg 1) hr0_le1)
      exact QRat.le_trans (QRat.add_le_add (QRat.le_refl _) (QRat.neg_le_neg hr0_sq_le1)) hr0_gap
  have h1pr_ge2 : QRat.ofNat 2 ≤ (1 : QRat) + r :=
    QRat.le_of_eqv_left (QRat.ofNat_add_eqv 1 1) (QRat.add_le_add (QRat.le_refl 1) hr_ge1)
  have h1pr_pos : (0 : QRat) < (1 : QRat) + r :=
    QRat.lt_of_lt_of_le (by rw [QRat.zero_lt_iff]; decide) h1pr_ge2
  let t : QRat := QRat.divPos s ((1 : QRat) + r) h1pr_pos
  have ht_pos : (0 : QRat) < t := QRat.mul_pos hs0 (QRat.invPos_pos _ h1pr_pos)
  have h2t_le_s : QRat.ofNat 2 * t ≤ s := by
    have h1 := QRat.mul_le_mul_of_nonneg_right (QRat.le_of_lt ht_pos) h1pr_ge2
    have h2 : ((1 : QRat) + r) * t ≈q s :=
      QRat.eqv_trans (QRat.mul_comm_eqv _ _) (QRat.divPos_mul_eqv s _ h1pr_pos)
    exact QRat.le_trans h1 (QRat.le_of_eqv h2)
  have ht_le_half : QRat.ofNat 2 * t ≤ (1 : QRat) := QRat.le_trans h2t_le_s hs1
  have ht_lt1 : t * t < (1 : QRat) := by
    have h4t2 : QRat.ofNat 4 * (t * t) ≤ (1 : QRat) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (QRat.mul_nonneg (qrat_ofNat_nonneg 2) (QRat.le_of_lt ht_pos)) ht_le_half
      have h2 := QRat.mul_le_mul_of_nonneg_right (qrat_ofNat_nonneg 1) ht_le_half
      have h3 := QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_of_eqv (QRat.mul_one_eqv 1)))
      have heq : QRat.ofNat 4 * (t * t) ≈q (QRat.ofNat 2 * t) * (QRat.ofNat 2 * t) := by
        unfold QRat.eqv; change (4 * (t.num * t.num)) * (((1 * t.den) * (1 * t.den) : Nat) : Int) =
          (2 * t.num * (2 * t.num)) * ((1 * (t.den * t.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.le_of_eqv_left heq h3
    have h3pos : (0 : QRat) < QRat.ofNat 3 * (t * t) :=
      QRat.mul_pos (by rw [QRat.zero_lt_iff]; decide) (QRat.mul_pos ht_pos ht_pos)
    have hsum : t * t + QRat.ofNat 3 * (t * t) ≈q QRat.ofNat 4 * (t * t) := by
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv _)) (QRat.eqv_refl _)) ?_
      refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 (QRat.ofNat 3) _)) ?_
      exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 3)) (QRat.eqv_refl _)
    have hlt := QRat.add_lt_add_of_le_of_lt (QRat.le_refl (t * t)) h3pos
    exact QRat.lt_of_lt_of_le (QRat.lt_of_le_of_lt (QRat.le_of_eqv (QRat.eqv_symm (QRat.add_zero_eqv _))) hlt)
      (QRat.le_trans (QRat.le_of_eqv hsum) h4t2)
  have h1mt2 : (0 : QRat) < (1 : QRat) - t * t := (QRat.sub_pos_iff _ _).mpr ht_lt1
  let u : QRat := QRat.divPos (QRat.ofNat 2 * t) ((1 : QRat) - t * t) h1mt2
  -- Show `0 ≤ u - s ≤ 1 / P`!
  -- Multiply `(u - s)` by `((1 - t^2) * (1 + r)^2)`!
  -- Note `(1 - t^2) * (1 + r)^2 = (1 + r)^2 - s^2 = 2*(1 + r) - e` where `e = (1 + s^2) - r^2 ∈ [0, 1/P]`!
  -- And `(u - s) * (1 - t^2) * (1 + r)^2 = 2*s*(1+r) - s*(2*(1+r) - e) = s * e`!
  let e : QRat := ((1 : QRat) + s * s) - r * r
  have he_nn : (0 : QRat) ≤ e := (QRat.sub_nonneg_iff _ _).mpr hr_sq_le
  have he_le : e ≤ QRat.mkFrac 1 P hP := hr_gap
  have he_le1 : e ≤ (1 : QRat) := by
    have h1 : QRat.mkFrac 1 P hP ≤ (1 : QRat) := by
      change (1 : Int) * 1 ≤ (1 : Int) * (P : Int); omega
    exact QRat.le_trans he_le h1
  let den : QRat := QRat.ofNat 2 * ((1 : QRat) + r) - e
  have hden_ge1 : (1 : QRat) ≤ den := by
    have h1 : QRat.ofNat 4 ≤ QRat.ofNat 2 * ((1 : QRat) + r) :=
      QRat.le_of_eqv_left (QRat.ofNat_mul_eqv 2 2)
        (QRat.mul_le_mul_of_nonneg_left (by rw [QRat.zero_le_iff]; decide) h1pr_ge2)
    have h2 : (1 : QRat) ≤ QRat.ofNat 4 - (1 : QRat) := by
      change (1 : Int) * 1 ≤ (4 * 1 + (-1) * 1) * 1; decide
    exact QRat.le_trans h2 (QRat.add_le_add h1 (QRat.neg_le_neg he_le1))
  have hden_pos : (0 : QRat) < den := QRat.lt_of_lt_of_le (by rw [QRat.zero_lt_iff]; decide) hden_ge1
  have hu_sub_mul : (u - s) * den ≈q s * e := by
    have ht1 : t * ((1 : QRat) + r) ≈q s := QRat.divPos_mul_eqv s _ h1pr_pos
    have hu1 : u * ((1 : QRat) - t * t) ≈q QRat.ofNat 2 * t := QRat.divPos_mul_eqv _ _ h1mt2
    -- Show `((1 - t^2) * (1 + r)^2) ≈q den`!
    have hden_eq : ((1 : QRat) - t * t) * (((1 : QRat) + r) * ((1 : QRat) + r)) ≈q den := by
      have hsq1 (x y : QRat) : (x * x) * (y * y) ≈q (x * y) * (x * y) := by
        unfold QRat.eqv; change (x.num * x.num * (y.num * y.num)) * (((x.den * y.den) * (x.den * y.den) : Nat) : Int) =
          (x.num * y.num * (x.num * y.num)) * (((x.den * x.den) * (y.den * y.den) : Nat) : Int)
        simp only [Int.natCast_mul]; ac_rfl
      have hneg (x y : QRat) : (-x) * y ≈q -(x * y) := by
        unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
          (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int); rw [Int.neg_mul]
      have h1 : ((1 : QRat) - t * t) * (((1 : QRat) + r) * ((1 : QRat) + r)) ≈q
                ((1 : QRat) + r) * ((1 : QRat) + r) - s * s :=
        QRat.eqv_trans (QRat.add_mul_eqv 1 (-(t * t)) _)
          (QRat.eqv_add_congr (QRat.one_mul_eqv _)
            (QRat.eqv_trans (hneg _ _) (QRat.eqv_neg_congr
              (QRat.eqv_trans (hsq1 t _) (QRat.eqv_mul_congr ht1 ht1)))))
      refine QRat.eqv_trans h1 ?_
      unfold den e QRat.eqv
      change (((1 * (r.den : Int) + r.num * 1) * (1 * (r.den : Int) + r.num * 1)) * ((s.den * s.den : Nat) : Int) +
              (-(s.num * s.num)) * (((1 * r.den) * (1 * r.den) : Nat) : Int)) *
             (((1 * (1 * r.den)) * ((1 * (s.den * s.den)) * (r.den * r.den)) : Nat) : Int) =
             ((2 * (1 * (r.den : Int) + r.num * 1)) * (((1 * (s.den * s.den)) * (r.den * r.den) : Nat) : Int) +
              (-((1 * (s.den * s.den : Nat) + s.num * s.num * 1) * ((r.den * r.den : Nat) : Int) +
                 (-(r.num * r.num)) * ((1 * (s.den * s.den) : Nat) : Int))) * ((1 * (1 * r.den) : Nat) : Int)) *
             ((((1 * r.den) * (1 * r.den)) * (s.den * s.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.one_mul, Int.mul_one]
      generalize r.num = rn; generalize s.num = sn
      generalize (r.den : Int) = rd; generalize (s.den : Int) = sd
      grind
    -- Also `u * den ≈q 2 * s * (1 + r)`!
    have hu_den : u * den ≈q QRat.ofNat 2 * ((1 : QRat) + r) * s := by
      refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl u) (QRat.eqv_symm hden_eq)) ?_
      refine QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv u _ _)) ?_
      refine QRat.eqv_trans (QRat.eqv_mul_congr hu1 (QRat.eqv_refl _)) ?_
      -- `(2 * t) * ((1 + r) * (1 + r)) ≈q 2 * (1 + r) * s`!
      refine QRat.eqv_trans (QRat.mul_assoc_eqv (QRat.ofNat 2) t _) ?_
      refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv t _ _))
          (QRat.eqv_trans (QRat.eqv_mul_congr ht1 (QRat.eqv_refl _)) (QRat.mul_comm_eqv s _)))) ?_
      exact QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)
    -- Therefore `(u - s) * den = u * den - s * den = 2(1+r)s - (2(1+r) - e)s = s * e`!
    have hneg (x y : QRat) : (-x) * y ≈q -(x * y) := by
      unfold QRat.eqv; change (-x.num) * y.num * ((x.den * y.den : Nat) : Int) =
        (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int); rw [Int.neg_mul]
    have h1 := QRat.eqv_trans (QRat.add_mul_eqv u (-s) den)
      (QRat.eqv_add_congr hu_den (QRat.eqv_trans (hneg s den) (QRat.eqv_neg_congr (QRat.mul_comm_eqv s den))))
    refine QRat.eqv_trans h1 ?_
    have hsd : den * s ≈q QRat.ofNat 2 * ((1 : QRat) + r) * s + -(e * s) :=
      QRat.eqv_trans (QRat.add_mul_eqv _ (-e) s) (QRat.eqv_add_congr (QRat.eqv_refl _) (hneg e s))
    have hna (X Y : QRat) : -(X + -Y) ≈q -X + Y := by
      unfold QRat.eqv
      change (-(X.num * (Y.den : Int) + (-Y.num) * (X.den : Int))) * ((X.den * Y.den : Nat) : Int) =
             ((-X.num) * (Y.den : Int) + Y.num * (X.den : Int)) * ((X.den * Y.den : Nat) : Int)
      congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _)
      (QRat.eqv_trans (QRat.eqv_neg_congr hsd) (hna _ _))) ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _)) ?_
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_neg_eqv _) (QRat.eqv_refl _)) ?_
    exact QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.mul_comm_eqv e s)
  -- Since `0 ≤ s * e ≤ 1 / P` and `1 ≤ den`, `0 ≤ u - s ≤ 1 / P`!
  have hu_ge_s : (0 : QRat) ≤ u - s := by
    have hse : (0 : QRat) ≤ s * e := QRat.mul_nonneg (QRat.le_of_lt hs0) he_nn
    have h1 := QRat.mul_le_mul_of_nonneg_right (QRat.le_of_lt (QRat.invPos_pos den hden_pos))
      (QRat.le_trans hse (QRat.le_of_eqv (QRat.eqv_symm hu_sub_mul)))
    have hL : (0 : QRat) * QRat.invPos den hden_pos ≈q 0 := QRat.zero_mul_eqv _
    have hR : ((u - s) * den) * QRat.invPos den hden_pos ≈q u - s :=
      QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _)
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_invPos_eqv den hden_pos))
          (QRat.mul_one_eqv _))
    exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm hL)) (QRat.le_trans h1 (QRat.le_of_eqv hR))
  have hu_sub_le : u - s ≤ QRat.mkFrac 1 P hP := by
    have h1 : u - s ≤ (u - s) * den :=
      QRat.le_of_eqv_left (QRat.eqv_symm (QRat.mul_one_eqv _))
        (QRat.mul_le_mul_of_nonneg_left hu_ge_s hden_ge1)
    have hse_le : s * e ≤ QRat.mkFrac 1 P hP :=
      QRat.le_trans (QRat.mul_le_mul_of_nonneg_right he_nn hs1)
        (QRat.le_trans (QRat.le_of_eqv (QRat.one_mul_eqv e)) he_le)
    exact QRat.le_trans h1 (QRat.le_trans (QRat.le_of_eqv hu_sub_mul) hse_le)
  have hsq_le : (u - s) * (u - s) ≤ QRat.mkFrac 1 (P * P) (Nat.mul_pos hP hP) := by
    have h1 : (u - s) * (u - s) ≤ QRat.mkFrac 1 P hP * QRat.mkFrac 1 P hP :=
      QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hu_ge_s hu_sub_le)
        (QRat.mul_le_mul_of_nonneg_right (by change (0 : Int) * (P : Int) ≤ 1 * 1; omega) hu_sub_le)
    have h2 : QRat.mkFrac 1 P hP * QRat.mkFrac 1 P hP ≈q QRat.mkFrac 1 (P * P) (Nat.mul_pos hP hP) := by
      unfold QRat.mkFrac QRat.eqv; change (1 * 1) * ((P * P : Nat) : Int) = 1 * ((P * P : Nat) : Int); simp
    exact QRat.le_trans h1 (QRat.le_of_eqv h2)
  refine ⟨t, ht_pos, h2t_le_s, ?_⟩
  have hsqeq := stereoPt_sq_eqv t h1mt2
  have hdist := stereoPt_sub_normSq_le u s
  have h4 := QRat.mul_le_mul_of_nonneg_left (by rw [QRat.zero_le_iff]; decide : (0 : QRat) ≤ QRat.ofNat 4) hsq_le
  have h4eq : QRat.ofNat 4 * QRat.mkFrac 1 (P * P) (Nat.mul_pos hP hP) ≈q
              QRat.mkFrac 4 (P * P) (Nat.mul_pos hP hP) := by
    unfold QRat.mkFrac QRat.eqv; change (4 * 1) * ((P * P : Nat) : Int) = 4 * ((1 * (P * P) : Nat) : Int); simp
  exact QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr hsqeq (eqv_refl _)))
    (QRat.le_trans hdist (QRat.le_trans h4 (QRat.le_of_eqv h4eq)))

/-- **WORLD-FIRST ZERO-MATHLIB EXACT UNIT-CIRCLE `2^m`-TH ROOTS OF UNITY IN `ℚ[i]`:**
    For EVERY `m ≥ 2` and EVERY precision `K ≥ 1`, constructs `ω ∈ QGauss = ℚ[i]` satisfying:
    1. `ω.normSq ≈q 1` (EXACT unit circle — ZERO radial drift for ALL powers `ω^k`!)
    2. `|ω^{2^{m-1}} + 1|^2 ≤ 1 / K` (half-period is `-1` to arbitrary rational accuracy!)
    3. `|ω - 1|^2 ≤ 64 / (2^m)^2` (angular step `≤ 8 / 2^m`, so `2^m` steps wrap cleanly!). -/
theorem exists_qgauss_root_2pow (m : Nat) (hm : 2 ≤ m) (K : Nat) (hK : 0 < K) :
    ∃ ω : QGauss,
      ω.normSq ≈q 1 ∧
      (ω.pow (2 ^ (m - 1)) + QGauss.one).normSq ≤ QRat.mkFrac 1 K hK ∧
      (ω - QGauss.one).normSq ≤ QRat.mkFrac 64 (2 ^ m * 2 ^ m) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) := by
  -- Stronger inductive invariant on `s : QRat`: `0 < s`, `2^m * s ≤ 4`, `|(stereoPt s)^{2^(m-1)} + 1|^2 ≤ 1 / K`!
  have hmain : ∀ k : Nat, ∀ K : Nat, (hK : 0 < K) →
      ∃ s : QRat, (0 : QRat) < s ∧ QRat.ofNat (2 ^ (k + 2)) * s ≤ QRat.ofNat 4 ∧
        ((stereoPt s).pow (2 ^ (k + 1)) + QGauss.one).normSq ≤ QRat.mkFrac 1 K hK := by
    intro k
    induction k with
    | zero =>
      intro K hK
      refine ⟨(1 : QRat), by rw [QRat.zero_lt_iff]; decide, by
        have : 2 ^ (0 + 2) = 4 := rfl
        rw [this]; exact QRat.le_of_eqv (QRat.mul_one_eqv (QRat.ofNat 4)), ?_⟩
      -- `stereoPt 1 ≈g (0, 1) = i`, so `(stereoPt 1)^2 + 1 ≈g 0`!
      have hi : stereoPt (1 : QRat) ≈g QGauss.imagI := by
        constructor
        · change QRat.divPos ((1 : QRat) - 1 * 1) ((1 : QRat) + 1 * 1) _ ≈q 0
          apply divPos_eqv_of_mul; unfold QRat.eqv; decide
        · change QRat.divPos (QRat.ofNat 2 * 1) ((1 : QRat) + 1 * 1) _ ≈q 1
          apply divPos_eqv_of_mul; unfold QRat.eqv; decide
      have hi2 : (stereoPt (1 : QRat)).pow 2 + QGauss.one ≈g QGauss.zero := by
        have h1 : (stereoPt (1 : QRat)).pow 2 ≈g QGauss.imagI * QGauss.imagI := by
          simp only [QGauss.pow]
          exact eqv_trans (eqv_mul_congr (one_mul_eqv _) (eqv_refl _)) (eqv_mul_congr hi hi)
        have h2 : QGauss.imagI * QGauss.imagI + QGauss.one ≈g QGauss.zero := by
          constructor <;> (unfold QGauss.imagI QGauss.one QGauss.zero QRat.eqv; decide)
        exact eqv_trans (eqv_add_congr h1 (eqv_refl _)) h2
      have h0 : ((stereoPt (1 : QRat)).pow 2 + QGauss.one).normSq ≈q 0 :=
        QRat.eqv_trans (QGauss.normSq_congr hi2) (by unfold QGauss.zero QGauss.normSq QRat.eqv; decide)
      exact QRat.le_of_eqv_left h0 (by change (0 : Int) * (K : Int) ≤ 1 * 1; omega)
    | succ k ih =>
      intro K hK
      have h4K : 0 < 4 * K := by omega
      rcases ih (4 * K) h4K with ⟨s, hs0, hs_le, hpow_s⟩
      have hs1 : s ≤ (1 : QRat) := by
        have h4 : 4 ≤ 2 ^ (k + 2) :=
          show 2 ^ 2 ≤ 2 ^ (k + 2) from Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ k + 2)
        have h4le : QRat.ofNat 4 * s ≤ QRat.ofNat (2 ^ (k + 2)) * s :=
          QRat.mul_le_mul_of_nonneg_right (QRat.le_of_lt hs0) ((QRat.ofNat_le_iff _ _).mpr h4)
        have hcomb := QRat.le_trans h4le hs_le
        have h4pos : (0 : QRat) < QRat.ofNat 4 := by rw [QRat.zero_lt_iff]; decide
        have hinv := QRat.mul_le_mul_of_nonneg_left (QRat.le_of_lt (QRat.invPos_pos _ h4pos)) hcomb
        have hL : QRat.invPos (QRat.ofNat 4) h4pos * (QRat.ofNat 4 * s) ≈q s :=
          QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
            (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.invPos_mul_eqv _ h4pos) (QRat.eqv_refl s)) (QRat.one_mul_eqv s))
        exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm hL))
          (QRat.le_trans hinv (QRat.le_of_eqv (QRat.invPos_mul_eqv _ h4pos)))
      let P : Nat := 2 ^ (k + 3) * K
      have hP : 0 < P := Nat.mul_pos (Nat.pow_pos (by omega)) hK
      rcases stereoHalfAngle s hs0 hs1 P hP with ⟨t, ht0, h2t_le, hsq_err⟩
      refine ⟨t, ht0, ?_, ?_⟩
      · have hpow2 : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := by rw [Nat.pow_succ]
        have hmul : QRat.ofNat (2 ^ (k + 1 + 2)) * t ≈q QRat.ofNat (2 ^ (k + 2)) * (QRat.ofNat 2 * t) := by
          rw [hpow2]
          exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.ofNat_mul_eqv _ 2) (QRat.eqv_refl t))
            (QRat.mul_assoc_eqv _ _ t)
        exact QRat.le_of_eqv_left hmul
          (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 ^ (k + 2))) h2t_le) hs_le)
      · -- Combine `|(z_t)^{2^{k+2}} - (z_s)^{2^{k+1}}|^2 ≤ 4^{k+1} * |z_t^2 - z_s|^2 ≤ 1 / (4 K)`
        -- with `|(z_s)^{2^{k+1}} + 1|^2 ≤ 1 / (4 K)` via parallelogram!
        let zt := stereoPt t
        let zs := stereoPt s
        have hzt_sq : zt.pow (2 ^ (k + 2)) ≈g (zt * zt).pow (2 ^ (k + 1)) := by
          have he : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [he]
          refine eqv_trans (pow_mul_eqv zt 2 (2 ^ (k + 1))) ?_
          have h2 : zt.pow 2 ≈g zt * zt := by
            simp only [QGauss.pow]; exact eqv_mul_congr (one_mul_eqv zt) (eqv_refl zt)
          have hpow_congr : ∀ n (a b : QGauss), a ≈g b → a.pow n ≈g b.pow n := by
            intro n a b hab; induction n with
            | zero => exact eqv_refl _
            | succ n ihn => simp only [QGauss.pow]; exact eqv_mul_congr ihn hab
          exact hpow_congr (2 ^ (k + 1)) (zt.pow 2) (zt * zt) h2
        have hzt2_norm : (zt * zt).normSq ≈q 1 :=
          QRat.eqv_trans (QGauss.normSq_mul zt zt)
            (QRat.eqv_trans (QRat.eqv_mul_congr (stereoPt_normSq t) (stereoPt_normSq t)) (QRat.mul_one_eqv 1))
        have hdiff1 := unit_pow2_sub_le hzt2_norm (stereoPt_normSq s) (k + 1)
        have hdiff2 : (zt.pow (2 ^ (k + 2)) - zs.pow (2 ^ (k + 1))).normSq ≤
                      QRat.mkFrac 1 (4 * K) h4K := by
          have h1 := QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr hzt_sq (eqv_refl _))) hdiff1
          have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4 ^ (k + 1))) hsq_err
          have h3 : QRat.ofNat (4 ^ (k + 1)) * QRat.mkFrac 4 (P * P) (Nat.mul_pos hP hP) ≤
                    QRat.mkFrac 1 (4 * K) h4K := by
            change ((4 ^ (k + 1) : Nat) : Int) * 4 * ((4 * K : Nat) : Int) ≤
                   1 * ((1 * (P * P) : Nat) : Int)
            have hnat : 4 ^ (k + 1) * 4 * (4 * K) ≤ P * P := by
              dsimp only [P]
              have h4p : ∀ j, 4 ^ j = 2 ^ j * 2 ^ j := by
                intro j; induction j with
                | zero => rfl
                | succ j ihj => rw [Nat.pow_succ 4 j, Nat.pow_succ 2 j, ihj]; grind
              have h4k3 : 4 ^ (k + 3) = 2 ^ (k + 3) * 2 ^ (k + 3) := h4p (k + 3)
              have h4exp : 4 ^ (k + 1) * 4 * 4 = 4 ^ (k + 3) := by
                conv => rhs; rw [show k + 3 = (k + 1) + 1 + 1 from by omega, Nat.pow_succ, Nat.pow_succ]
              have hKK : K ≤ K * K := by
                have := Nat.mul_le_mul_right K hK; simpa using this
              calc 4 ^ (k + 1) * 4 * (4 * K)
                  = (4 ^ (k + 1) * 4 * 4) * K := by ac_rfl
                _ = (2 ^ (k + 3) * 2 ^ (k + 3)) * K := by rw [h4exp, h4k3]
                _ ≤ (2 ^ (k + 3) * 2 ^ (k + 3)) * (K * K) := Nat.mul_le_mul_left _ hKK
                _ = (2 ^ (k + 3) * K) * (2 ^ (k + 3) * K) := by ac_rfl
            have h4cast : (4 : Int) = ((4 : Nat) : Int) := rfl
            rw [Nat.one_mul, Int.one_mul, h4cast, ← Int.natCast_mul, ← Int.natCast_mul]
            exact Int.ofNat_le.mpr hnat
          exact QRat.le_trans h1 (QRat.le_trans h2 h3)
        -- Split `zt^{2^{k+2}} + 1 = (zt^{2^{k+2}} - zs^{2^{k+1}}) + (zs^{2^{k+1}} + 1)`!
        have hsplit : zt.pow (2 ^ (k + 2)) + QGauss.one ≈g
            (zt.pow (2 ^ (k + 2)) - zs.pow (2 ^ (k + 1))) + (zs.pow (2 ^ (k + 1)) + QGauss.one) := by
          have qs (a b c : QRat) : (a - b) + (b + c) ≈q a + c := by
            refine QRat.eqv_trans (QRat.add_assoc_eqv a (-b) (b + c)) ?_
            refine QRat.eqv_add_congr (QRat.eqv_refl a) ?_
            refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv (-b) b c)) ?_
            exact QRat.eqv_trans (QRat.eqv_add_congr
              (QRat.eqv_trans (QRat.add_comm_eqv (-b) b) (QRat.add_neg_eqv b)) (QRat.eqv_refl c))
              (QRat.zero_add_eqv c)
          exact eqv_symm ⟨qs _ _ _, qs _ _ _⟩
        have hpar := QGauss.normSq_add_le
          (zt.pow (2 ^ (k + 2)) - zs.pow (2 ^ (k + 1))) (zs.pow (2 ^ (k + 1)) + QGauss.one)
        have hsum_le : QRat.ofNat 2 * (zt.pow (2 ^ (k + 2)) - zs.pow (2 ^ (k + 1))).normSq +
                       QRat.ofNat 2 * (zs.pow (2 ^ (k + 1)) + QGauss.one).normSq ≤
                       QRat.mkFrac 1 K hK := by
          have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hdiff2
          have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hpow_s
          have h3 : QRat.ofNat 2 * QRat.mkFrac 1 (4 * K) h4K +
                    QRat.ofNat 2 * QRat.mkFrac 1 (4 * K) h4K ≤ QRat.mkFrac 1 K hK := by
            change ((2 * 1) * ((1 * (4 * K) : Nat) : Int) + (2 * 1) * ((1 * (4 * K) : Nat) : Int)) * (K : Int) ≤
                   1 * (((1 * (4 * K)) * (1 * (4 * K)) : Nat) : Int)
            simp only [Int.natCast_mul, Int.one_mul, Int.mul_one]; grind
          exact QRat.le_trans (QRat.add_le_add h1 h2) h3
        exact QRat.le_of_eqv_left (QGauss.normSq_congr hsplit) (QRat.le_trans hpar hsum_le)
  rcases hmain (m - 2) K hK with ⟨s, hs0, hs_le, hpow⟩
  have hm2 : m - 2 + 2 = m := by omega
  have hm1 : m - 2 + 1 = m - 1 := by omega
  rw [hm2] at hs_le; rw [hm1] at hpow
  refine ⟨stereoPt s, stereoPt_normSq s, hpow, ?_⟩
  -- `|stereoPt s - 1|^2 = |stereoPt s - stereoPt 0|^2 ≤ 4 * s^2 ≤ 64 / (2^m)^2`!
  have hst0 : stereoPt (0 : QRat) ≈g QGauss.one := by
    constructor
    · change QRat.divPos ((1 : QRat) - 0 * 0) ((1 : QRat) + 0 * 0) _ ≈q 1
      apply divPos_eqv_of_mul; unfold QRat.eqv; decide
    · change QRat.divPos (QRat.ofNat 2 * 0) ((1 : QRat) + 0 * 0) _ ≈q 0
      apply divPos_eqv_of_mul; unfold QRat.eqv; decide
  have hdist := stereoPt_sub_normSq_le s 0
  have hs0_sub : (s - 0) * (s - 0) ≈q s * s := by
    have h1 : s - 0 ≈q s := QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl s) (by unfold QRat.eqv; decide))
      (QRat.add_zero_eqv s)
    exact QRat.eqv_mul_congr h1 h1
  have hM2_pos : 0 < 2 ^ m * 2 ^ m := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hsq_s : QRat.ofNat (2 ^ m * 2 ^ m) * (s * s) ≤ QRat.ofNat 16 := by
    have h1 := QRat.mul_le_mul_of_nonneg_left (QRat.mul_nonneg (qrat_ofNat_nonneg (2 ^ m)) (QRat.le_of_lt hs0)) hs_le
    have h2 := QRat.mul_le_mul_of_nonneg_right (qrat_ofNat_nonneg 4) hs_le
    have h3 := QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_of_eqv (QRat.eqv_symm (QRat.ofNat_mul_eqv 4 4))))
    have heq : QRat.ofNat (2 ^ m * 2 ^ m) * (s * s) ≈q
               (QRat.ofNat (2 ^ m) * s) * (QRat.ofNat (2 ^ m) * s) := by
      unfold QRat.eqv
      change (((2 ^ m * 2 ^ m : Nat) : Int) * (s.num * s.num)) * (((1 * s.den) * (1 * s.den) : Nat) : Int) =
             (((2 ^ m : Nat) : Int) * s.num * (((2 ^ m : Nat) : Int) * s.num)) * ((1 * (s.den * s.den) : Nat) : Int)
      simp only [Int.natCast_mul]; ac_rfl
    exact QRat.le_of_eqv_left heq h3
  have h4s : QRat.ofNat 4 * (s * s) ≤ QRat.mkFrac 64 (2 ^ m * 2 ^ m) hM2_pos := by
    have hM2_qpos : (0 : QRat) < QRat.ofNat (2 ^ m * 2 ^ m) := by
      rw [QRat.zero_lt_iff]; change (0 : Int) < ((2 ^ m * 2 ^ m : Nat) : Int); exact_mod_cast hM2_pos
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) hsq_s
    have hinv := QRat.mul_le_mul_of_nonneg_right (QRat.le_of_lt (QRat.invPos_pos _ hM2_qpos)) hmul
    have hL : (QRat.ofNat 4 * (QRat.ofNat (2 ^ m * 2 ^ m) * (s * s))) *
              QRat.invPos (QRat.ofNat (2 ^ m * 2 ^ m)) hM2_qpos ≈q QRat.ofNat 4 * (s * s) := by
      refine QRat.eqv_trans (QRat.mul_assoc_eqv (QRat.ofNat 4) _ _) ?_
      refine QRat.eqv_mul_congr (QRat.eqv_refl _) ?_
      refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _)) ?_
      refine QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _) ?_
      exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_invPos_eqv _ hM2_qpos))
        (QRat.mul_one_eqv _)
    have hR : (QRat.ofNat 4 * QRat.ofNat 16) * QRat.invPos (QRat.ofNat (2 ^ m * 2 ^ m)) hM2_qpos ≈q
              QRat.mkFrac 64 (2 ^ m * 2 ^ m) hM2_pos := by
      unfold QRat.mkFrac QRat.invPos QRat.ofNat QRat.eqv
      change (4 * 16 * 1) * ((2 ^ m * 2 ^ m : Nat) : Int) = 64 * ((1 * 1 * (2 ^ m * 2 ^ m) : Nat) : Int)
      simp
    exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm hL)) (QRat.le_trans hinv (QRat.le_of_eqv hR))
  exact QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr (eqv_refl _) (eqv_symm hst0)))
    (QRat.le_trans hdist (QRat.le_trans (QRat.le_of_eqv (QRat.eqv_mul_congr (QRat.eqv_refl _) hs0_sub)) h4s))

/-! ### Exact Quasi-Orthogonality & Non-Degeneracy of `2^m`-th Roots of Unity -/

/-- Exact period error: if `|ω^{M/2} + 1|^2 ≤ 1 / K`, then `|ω^M - 1|^2 ≤ 4 / K`! -/
theorem root_period_err {ω : QGauss} {M K : Nat} (hK : 0 < K)
    (hnorm : ω.normSq ≈q 1) (hM2 : 2 ∣ M)
    (hhalf : (ω.pow (M / 2) + QGauss.one).normSq ≤ QRat.mkFrac 1 K hK) :
    (ω.pow M - QGauss.one).normSq ≤ QRat.mkFrac 4 K hK := by
  let v := ω.pow (M / 2)
  have hM : M = M / 2 + M / 2 := by rcases hM2 with ⟨q, hq⟩; omega
  have hv2 : ω.pow M ≈g v * v := by
    conv => lhs; rw [hM]
    exact pow_add_eqv ω (M / 2) (M / 2)
  have h1sq : QGauss.one ≈g QGauss.one * QGauss.one := eqv_symm (mul_one_eqv QGauss.one)
  have hfac : v * v - QGauss.one ≈g (v + QGauss.one) * (v - QGauss.one) := by
    -- Directly verify `(v + 1) * (v - 1) ≈g v * v - 1`!
    refine eqv_symm (eqv_trans (add_mul_eqv v QGauss.one (v - QGauss.one)) ?_)
    refine eqv_trans (eqv_add_congr (mul_sub_eqv v v QGauss.one) (one_mul_eqv _)) ?_
    refine eqv_trans (eqv_add_congr (eqv_sub_congr (eqv_refl _) (mul_one_eqv v)) (eqv_refl _)) ?_
    have qs (a b c : QRat) : (a - b) + (b - c) ≈q a - c := by
      refine QRat.eqv_trans (QRat.add_assoc_eqv a (-b) (b + -c)) ?_
      refine QRat.eqv_add_congr (QRat.eqv_refl a) ?_
      refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv (-b) b (-c))) ?_
      exact QRat.eqv_trans (QRat.eqv_add_congr
        (QRat.eqv_trans (QRat.add_comm_eqv (-b) b) (QRat.add_neg_eqv b)) (QRat.eqv_refl _))
        (QRat.zero_add_eqv (-c))
    exact ⟨qs _ _ _, qs _ _ _⟩
  have hvm1 : (v - QGauss.one).normSq ≤ QRat.ofNat 4 := by
    have h1 := normSq_sub_le v QGauss.one
    have h2 : QRat.ofNat 2 * v.normSq + QRat.ofNat 2 * QGauss.one.normSq ≈q QRat.ofNat 4 := by
      have ha := QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat 2)) (pow_normSq_one hnorm (M / 2))) (QRat.mul_one_eqv _)
      have hb : QRat.ofNat 2 * QGauss.one.normSq ≈q QRat.ofNat 2 := by
        unfold QGauss.one QGauss.normSq QRat.eqv; decide
      exact QRat.eqv_trans (QRat.eqv_add_congr ha hb) (QRat.eqv_symm (QRat.ofNat_add_eqv 2 2))
    exact QRat.le_trans h1 (QRat.le_of_eqv h2)
  have hprod : (ω.pow M - QGauss.one).normSq ≤ QRat.mkFrac 1 K hK * QRat.ofNat 4 :=
    QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_congr (eqv_trans (eqv_sub_congr hv2 (eqv_refl _)) hfac))
      (QGauss.normSq_mul _ _))
      (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hvm1)
        (QRat.mul_le_mul_of_nonneg_right (by rw [QRat.zero_le_iff]; decide) hhalf))
  have h4eq : QRat.mkFrac 1 K hK * QRat.ofNat 4 ≈q QRat.mkFrac 4 K hK := by
    unfold QRat.mkFrac QRat.eqv; change (1 * 4) * (K : Int) = 4 * ((K * 1 : Nat) : Int); simp
  exact QRat.le_trans hprod (QRat.le_of_eqv h4eq)

private theorem qrat_4_le_2x_plus_2 (x : QRat) (h : QRat.ofNat 4 ≤ QRat.ofNat 2 * x + QRat.ofNat 2) :
    (1 : QRat) ≤ x := by
  change (4 : Int) * ((1 * x.den * 1 : Nat) : Int) ≤ ((2 * x.num) * 1 + 2 * ((1 * x.den : Nat) : Int)) * 1 at h
  change (1 : Int) * (x.den : Int) ≤ x.num * 1
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul, Nat.mul_one] at h ⊢; omega

private theorem qrat_1_le_m2_mul (m2 : Nat) (hm2 : 0 < m2) (x : QRat)
    (h : (1 : QRat) ≤ QRat.ofNat m2 * x) : QRat.mkFrac 1 m2 hm2 ≤ x := by
  change (1 : Int) * ((1 * x.den : Nat) : Int) ≤ ((m2 : Int) * x.num) * 1 at h
  change (1 : Int) * (x.den : Int) ≤ x.num * (m2 : Int)
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul] at h ⊢
  rw [Int.mul_comm] at h; exact h

private theorem qrat_div_sq_bound (M K : Nat) (hM : 0 < M) (hK : 0 < K) (x : QRat)
    (h : QRat.mkFrac 1 (M * M) (Nat.mul_pos hM hM) * x ≤ QRat.mkFrac (4 * (M * M)) K hK) :
    x ≤ QRat.mkFrac (4 * (M * M * (M * M))) K hK := by
  change (1 * x.num) * (K : Int) ≤ ((4 * (M * M) : Nat) : Int) * (((M * M) * x.den : Nat) : Int) at h
  change x.num * (K : Int) ≤ ((4 * (M * M * (M * M)) : Nat) : Int) * (x.den : Int)
  simp only [Int.natCast_mul, Int.one_mul] at h ⊢
  have hr : ((4 : Nat) : Int) * ((M : Int) * (M : Int)) * ((M : Int) * (M : Int) * (x.den : Int)) =
            ((4 : Nat) : Int) * ((M : Int) * (M : Int) * ((M : Int) * (M : Int))) * (x.den : Int) := by ac_rfl
  rw [hr] at h; exact h

/-- **Non-Degeneracy of EVERY Nonzero Frequency `1 ≤ r < 2^m`:**
    If `K ≥ M^2` (`M = 2^m`), then `|ω^r - 1|^2 ≥ 1 / M^2` for ALL `1 ≤ r < M`! -/
theorem root_freq_lower_bound {ω : QGauss} {m K : Nat} (hm : 2 ≤ m) (hK : 0 < K)
    (hKbig : 2 ^ m * 2 ^ m ≤ K)
    (hnorm : ω.normSq ≈q 1)
    (hhalf : (ω.pow (2 ^ (m - 1)) + QGauss.one).normSq ≤ QRat.mkFrac 1 K hK)
    (r : Nat) (hr0 : 1 ≤ r) (hrM : r < 2 ^ m) :
    QRat.mkFrac 1 (2 ^ m * 2 ^ m) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) ≤
    (ω.pow r - QGauss.one).normSq := by
  let M := 2 ^ m
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  -- Factor `r = 2^a * u` with `u` odd and `a < m`!
  have hfac : ∀ n, 1 ≤ n → n < 2 ^ m → ∃ a u, a < m ∧ u % 2 = 1 ∧ n = 2 ^ a * u := by
    intro n
    have hstrong : ∀ B, ∀ n ≤ B, 1 ≤ n → n < 2 ^ m → ∃ a u, a < m ∧ u % 2 = 1 ∧ n = 2 ^ a * u := by
      intro B
      induction B with
      | zero => intro n h1 h2 _; omega
      | succ B ih =>
        intro n hB hn1 hnM
        by_cases hodd : n % 2 = 1
        · exact ⟨0, n, by omega, hodd, by simp⟩
        · have hev : n % 2 = 0 := by omega
          have hdiv_pos : 1 ≤ n / 2 := by omega
          have hdiv_lt : n / 2 < n := by omega
          rcases ih (n / 2) (by omega) hdiv_pos (by omega) with ⟨a, u, ha, hu, heq⟩
          have hneq : n = 2 ^ (a + 1) * u := by
            have : n = 2 * (n / 2) := by omega
            rw [this, heq, Nat.pow_succ]; ac_rfl
          have ha1 : a + 1 < m := by
            apply Classical.byContradiction; intro hge
            have h1 : 2 ^ m ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + 1) * u := by
              have := Nat.mul_le_mul_left (2 ^ (a + 1)) (by omega : 1 ≤ u); simpa using this
            omega
          exact ⟨a + 1, u, ha1, hu, hneq⟩
    exact hstrong n n (Nat.le_refl n)
  rcases hfac r hr0 hrM with ⟨a, u, ha, hu_odd, hr_eq⟩
  let q := 2 ^ (m - 1 - a)
  have hrq : r * q = 2 ^ (m - 1) * u := by
    dsimp only [q]; rw [hr_eq]
    have hexp : a + (m - 1 - a) = m - 1 := by omega
    calc 2 ^ a * u * 2 ^ (m - 1 - a) = (2 ^ a * 2 ^ (m - 1 - a)) * u := by ac_rfl
      _ = 2 ^ (a + (m - 1 - a)) * u := by rw [Nat.pow_add]
      _ = 2 ^ (m - 1) * u := by rw [hexp]
  -- Let `v = ω^{2^(m-1)}`. Since `u` is odd, `(-v)^u = -(v^u)`, so `|v^u + 1|^2 = |(-v)^u - 1|^2 ≤ u^2 * |v + 1|^2 ≤ M^2 / K ≤ 1`!
  let v := ω.pow (2 ^ (m - 1))
  have hv_norm : (-v).normSq ≈q 1 := QRat.eqv_trans (normSq_neg v) (pow_normSq_one hnorm (2 ^ (m - 1)))
  have hneg_pow_odd : ∀ k, (-v).pow (2 * k + 1) ≈g -(v.pow (2 * k + 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [QGauss.pow]
      exact eqv_trans (one_mul_eqv (-v)) (eqv_neg_congr (eqv_symm (one_mul_eqv v)))
    | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [he]
      have h1 : (-v).pow ((2 * k + 1) + 2) ≈g (-v).pow (2 * k + 1) * ((-v) * (-v)) := by
        simp only [QGauss.pow]
        exact eqv_trans (mul_assoc_eqv _ _ _) (eqv_refl _)
      have h2 : (-v) * (-v) ≈g v * v := by
        have hneg_l (x y : QGauss) : (-x) * y ≈g -(x * y) :=
          eqv_trans (mul_comm_eqv _ _) (eqv_trans (mul_neg_eqv y x) (eqv_neg_congr (mul_comm_eqv y x)))
        have hnn (x : QGauss) : -(-x) ≈g x := by
          have qnn (a : QRat) : -(-a) ≈q a := by
            unfold QRat.eqv; change (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int); rw [Int.neg_neg]
          exact ⟨qnn _, qnn _⟩
        exact eqv_trans (hneg_l v (-v)) (eqv_trans (eqv_neg_congr (mul_neg_eqv v v)) (hnn _))
      have h3 : -(v.pow (2 * k + 1)) * (v * v) ≈g -(v.pow ((2 * k + 1) + 2)) := by
        have hneg_l (x y : QGauss) : (-x) * y ≈g -(x * y) :=
          eqv_trans (mul_comm_eqv _ _) (eqv_trans (mul_neg_eqv y x) (eqv_neg_congr (mul_comm_eqv y x)))
        refine eqv_trans (hneg_l _ _) (eqv_neg_congr ?_)
        simp only [QGauss.pow]; exact eqv_symm (mul_assoc_eqv _ _ _)
      exact eqv_trans h1 (eqv_trans (eqv_mul_congr ih h2) h3)
  have hu_eq : u = 2 * (u / 2) + 1 := by omega
  have hvu_neg : v.pow u + QGauss.one ≈g -((-v).pow u - QGauss.one) := by
    have h1 := hneg_pow_odd (u / 2)
    rw [← hu_eq] at h1
    have hqs (a b : QRat) : -(-a - b) ≈q a + b := by
      unfold QRat.eqv
      change (-((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
             (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
      congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
    exact eqv_symm (eqv_trans (eqv_neg_congr (eqv_sub_congr h1 (eqv_refl QGauss.one)))
      ⟨hqs _ _, hqs _ _⟩)
  have hneg_v_sub : (-v - QGauss.one).normSq ≈q (v + QGauss.one).normSq := by
    have h : -v - QGauss.one ≈g -(v + QGauss.one) := by
      have qna (a b : QRat) : -a - b ≈q -(a + b) := by
        unfold QRat.eqv
        change ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int) =
               (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int)
        congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
      exact ⟨qna _ _, qna _ _⟩
    exact QRat.eqv_trans (QGauss.normSq_congr h) (normSq_neg _)
  have hu_le_M : u ≤ M := by
    have h1 : 1 ≤ 2 ^ a := Nat.pow_pos (by omega)
    have h2 : u ≤ 2 ^ a * u := by have := Nat.mul_le_mul_right u h1; simpa using this
    omega
  have hvu_err : (ω.pow (r * q) + QGauss.one).normSq ≤ (1 : QRat) := by
    have hpow_rq : ω.pow (r * q) ≈g v.pow u := by rw [hrq]; exact pow_mul_eqv ω (2 ^ (m - 1)) u
    have h1 := unit_pow_sub_one_le hv_norm u
    have h2 := QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_congr
      (eqv_trans (eqv_add_congr hpow_rq (eqv_refl _)) hvu_neg)) (normSq_neg _)) h1
    have h3 : QRat.ofNat (u * u) * (-v - QGauss.one).normSq ≤ QRat.ofNat (M * M) * QRat.mkFrac 1 K hK :=
      QRat.le_trans
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (u * u))
          (QRat.le_of_eqv_left hneg_v_sub hhalf))
        (QRat.mul_le_mul_of_nonneg_right (qrat_mkFrac_nonneg 1 K hK (by omega))
          ((QRat.ofNat_le_iff _ _).mpr (Nat.mul_le_mul hu_le_M hu_le_M)))
    have h4 : QRat.ofNat (M * M) * QRat.mkFrac 1 K hK ≤ (1 : QRat) := by
      change ((M * M : Nat) : Int) * 1 * 1 ≤ 1 * ((1 * K : Nat) : Int)
      simp only [Int.mul_one, Int.one_mul, Nat.one_mul]; exact_mod_cast hKbig
    exact QRat.le_trans h2 (QRat.le_trans h3 h4)
  -- Since `2 = (1 - ω^{rq}) + (ω^{rq} + 1)`, `4 ≤ 2 * |ω^{rq} - 1|^2 + 2 * |ω^{rq} + 1|^2 ≤ 2 * |ω^{rq} - 1|^2 + 2`,
  -- so `1 ≤ |ω^{rq} - 1|^2`!
  have hwrq_ge1 : (1 : QRat) ≤ (ω.pow (r * q) - QGauss.one).normSq := by
    have h2eq : QGauss.one + QGauss.one ≈g (QGauss.one - ω.pow (r * q)) + (ω.pow (r * q) + QGauss.one) := by
      have qs (a b : QRat) : (a - b) + (b + a) ≈q a + a := by
        refine QRat.eqv_trans (QRat.add_assoc_eqv a (-b) (b + a)) ?_
        refine QRat.eqv_add_congr (QRat.eqv_refl a) ?_
        refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv (-b) b a)) ?_
        exact QRat.eqv_trans (QRat.eqv_add_congr
          (QRat.eqv_trans (QRat.add_comm_eqv (-b) b) (QRat.add_neg_eqv b)) (QRat.eqv_refl a))
          (QRat.zero_add_eqv a)
      exact eqv_symm ⟨qs _ _, qs _ _⟩
    have h4 : (QGauss.one + QGauss.one).normSq ≈q QRat.ofNat 4 := by
      unfold QGauss.one QGauss.normSq QRat.eqv; decide
    have hpar := QGauss.normSq_add_le (QGauss.one - ω.pow (r * q)) (ω.pow (r * q) + QGauss.one)
    have hcomm := normSq_sub_comm QGauss.one (ω.pow (r * q))
    have hcomb : QRat.ofNat 4 ≤ QRat.ofNat 2 * (ω.pow (r * q) - QGauss.one).normSq + QRat.ofNat 2 := by
      have h1 := QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_symm h4) (QGauss.normSq_congr h2eq)) hpar
      have h2 := QRat.add_le_add
        (QRat.le_of_eqv (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat 2)) hcomm))
        (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hvu_err)
          (QRat.le_of_eqv (QRat.mul_one_eqv _)))
      exact QRat.le_trans h1 h2
    exact qrat_4_le_2x_plus_2 _ hcomb
  -- Now `1 ≤ |ω^{r*q} - 1|^2 = |(ω^r)^q - 1|^2 ≤ q^2 * |ω^r - 1|^2 ≤ M^2 * |ω^r - 1|^2`!
  have hq_le_M : q ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hlip := unit_pow_sub_one_le (pow_normSq_one hnorm r) q
  have h1le : (1 : QRat) ≤ QRat.ofNat (M * M) * (ω.pow r - QGauss.one).normSq := by
    have h1 := QRat.le_trans hwrq_ge1
      (QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr (pow_mul_eqv ω r q) (eqv_refl _))) hlip)
    have h2 := QRat.mul_le_mul_of_nonneg_right (QGauss.normSq_nonneg (ω.pow r - QGauss.one))
      ((QRat.ofNat_le_iff _ _).mpr (Nat.mul_le_mul hq_le_M hq_le_M))
    exact QRat.le_trans h1 h2
  exact qrat_1_le_m2_mul (M * M) (Nat.mul_pos hMpos hMpos) _ h1le

/-- **Exact Quasi-Orthogonality Geometric Sum Bound (`1 ≤ r < 2^m`):**
    `|∑_{x < M} ω^{r x}|^2 ≤ 4 * M^4 / K` (and for `|∑_{x < M} (ω^{r x}).conj|^2` identically)! -/
theorem root_geom_sum_bound {ω : QGauss} {m K : Nat} (hm : 2 ≤ m) (hK : 0 < K)
    (hKbig : 2 ^ m * 2 ^ m ≤ K)
    (hnorm : ω.normSq ≈q 1)
    (hhalf : (ω.pow (2 ^ (m - 1)) + QGauss.one).normSq ≤ QRat.mkFrac 1 K hK)
    (r : Nat) (hr0 : 1 ≤ r) (hrM : r < 2 ^ m) :
    (gsum (fun x : Fin (2 ^ m) => ω.pow (r * x.val))).normSq ≤
      QRat.mkFrac (4 * (2 ^ m * 2 ^ m * (2 ^ m * 2 ^ m))) K hK := by
  let M := 2 ^ m
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  have hM2 : 2 ∣ M := by
    dsimp only [M]
    have : m = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact ⟨2 ^ (m - 1), by ac_rfl⟩
  have hMhalf : M / 2 = 2 ^ (m - 1) := by
    dsimp only [M]
    have : m = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.mul_div_cancel _ (by omega)
  have hper := root_period_err hK hnorm hM2 (hMhalf.symm ▸ hhalf)
  have hfreq := root_freq_lower_bound hm hK hKbig hnorm hhalf r hr0 hrM
  -- Telescoping: `(ω^r - 1) * ∑_{x < M} ω^{r x} ≈g (ω^r)^M - 1 ≈g (ω^M)^r - 1`!
  have htele : (ω.pow r - QGauss.one) * gsum (fun x : Fin M => ω.pow (r * x.val)) ≈g
               (ω.pow M).pow r - QGauss.one := by
    have h1 : gsum (fun x : Fin M => ω.pow (r * x.val)) ≈g gsum (fun x : Fin M => (ω.pow r).pow x.val) :=
      gsum_congr (fun x => pow_mul_eqv ω r x.val)
    have h2 : ∀ n, (ω.pow r - QGauss.one) * gsum (fun x : Fin n => (ω.pow r).pow x.val) ≈g
                   (ω.pow r).pow n - QGauss.one := by
      intro n; induction n with
      | zero =>
        simp only [gsum, QGauss.pow]
        exact eqv_trans (mul_zero_eqv _) (eqv_symm (sub_self_eqv _))
      | succ n ihn =>
        simp only [gsum, QGauss.pow]
        refine eqv_trans (mul_add_eqv _ _ _) ?_
        refine eqv_trans (eqv_add_congr ihn
          (eqv_trans (sub_mul_eqv _ _ _) (eqv_sub_congr (mul_comm_eqv _ _) (one_mul_eqv _)))) ?_
        have qs (a b c : QRat) : (a - b) + (c - a) ≈q c - b := by
          refine QRat.eqv_trans (QRat.add_assoc_eqv a (-b) (c + -a)) ?_
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl a)
            (QRat.eqv_trans (QRat.add_comm_eqv (-b) (c + -a)) (QRat.add_assoc_eqv c (-a) (-b)))) ?_
          refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv a c (-a + -b))) ?_
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv a c) (QRat.eqv_refl _)) ?_
          refine QRat.eqv_trans (QRat.add_assoc_eqv c a (-a + -b)) ?_
          exact QRat.eqv_add_congr (QRat.eqv_refl c)
            (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv a (-a) (-b)))
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_neg_eqv a) (QRat.eqv_refl _))
                (QRat.zero_add_eqv (-b))))
        exact ⟨qs _ _ _, qs _ _ _⟩
    have h3 : (ω.pow r).pow M ≈g (ω.pow M).pow r :=
      eqv_trans (eqv_symm (pow_mul_eqv ω r M)) (by rw [Nat.mul_comm]; exact pow_mul_eqv ω M r)
    exact eqv_trans (eqv_mul_congr (eqv_refl _) h1)
      (eqv_trans (h2 M) (eqv_sub_congr h3 (eqv_refl _)))
  -- Upper bound on `|(ω^M)^r - 1|^2 ≤ r^2 * |ω^M - 1|^2 ≤ M^2 * (4 / K)`!
  have hnum : ((ω.pow M).pow r - QGauss.one).normSq ≤ QRat.mkFrac (4 * (M * M)) K hK := by
    have h1 := unit_pow_sub_one_le (pow_normSq_one hnorm M) r
    have hrle : r * r ≤ M * M := Nat.mul_le_mul (Nat.le_of_lt hrM) (Nat.le_of_lt hrM)
    have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (r * r)) hper
    have h3 := QRat.mul_le_mul_of_nonneg_right (qrat_mkFrac_nonneg 4 K hK (by omega))
      ((QRat.ofNat_le_iff _ _).mpr hrle)
    have h4 : QRat.ofNat (M * M) * QRat.mkFrac 4 K hK ≈q QRat.mkFrac (4 * (M * M)) K hK := by
      unfold QRat.mkFrac QRat.eqv
      change (((M * M : Nat) : Int) * 4) * (K : Int) = ((4 * (M * M) : Nat) : Int) * ((1 * K : Nat) : Int)
      simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
    exact QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_trans h3 (QRat.le_of_eqv h4)))
  -- Divide `|ω^r - 1|^2 * |S|^2 = |(ω^M)^r - 1|^2 ≤ 4 M^2 / K` by `|ω^r - 1|^2 ≥ 1 / M^2`!
  have hprod : QRat.mkFrac 1 (M * M) (Nat.mul_pos hMpos hMpos) *
      (gsum (fun x : Fin M => ω.pow (r * x.val))).normSq ≤ QRat.mkFrac (4 * (M * M)) K hK :=
    QRat.le_trans (QRat.mul_le_mul_of_nonneg_right (QGauss.normSq_nonneg _) hfreq)
      (QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_symm (QGauss.normSq_mul _ _)) (QGauss.normSq_congr htele)) hnum)
  exact qrat_div_sq_bound M K hMpos hK _ hprod

end QGaussExtra

/-! ## Section 4: Same-Parity Balanced-Function Roth Fourier Step (`roth_density_increment_step`) -/

section RothStep

open QRat QGauss QGaussExtra

/-- Helper: `qrat_lt_trans`! -/
private theorem qrat_lt_trans {a b c : QRat} (h1 : a < b) (h2 : b < c) : a < c :=
  QRat.lt_of_lt_of_le h1 (QRat.le_of_lt h2)

private theorem qrat_x_le_8y_plus_1 (X : Nat) (Y : QRat) (hX : 2 ≤ X)
    (h : QRat.ofNat X ≤ QRat.ofNat 8 * Y + (1 : QRat)) : QRat.ofNat X ≤ QRat.ofNat 16 * Y := by
  change (X : Int) * ((1 * Y.den * 1 : Nat) : Int) ≤ ((8 * Y.num) * 1 + 1 * ((1 * Y.den : Nat) : Int)) * 1 at h
  change (X : Int) * ((1 * Y.den : Nat) : Int) ≤ (16 * Y.num) * 1
  simp only [Int.mul_one, Int.one_mul, Nat.one_mul, Nat.mul_one] at h ⊢
  have hYd : (1 : Int) ≤ (Y.den : Int) := by have := Y.den_pos; omega
  have h2Yd : 2 * (Y.den : Int) ≤ (X : Int) * (Y.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hX) (by omega)
  omega

private theorem qrat_1_plus_800g_le_a4 (A4 : Nat) (G : QRat) (hA4 : 256 ≤ A4)
    (h : QRat.ofNat 1024 * G ≤ QRat.ofNat A4) : (1 : QRat) + QRat.ofNat 800 * G ≤ QRat.ofNat A4 := by
  change (1024 * G.num) * 1 ≤ (A4 : Int) * ((1 * G.den : Nat) : Int) at h
  change (1 * ((1 * G.den : Nat) : Int) + (800 * G.num) * 1) * 1 ≤ (A4 : Int) * ((1 * (1 * G.den) : Nat) : Int)
  simp only [Int.mul_one, Int.one_mul, Nat.one_mul] at h ⊢
  have hGd : (1 : Int) ≤ (G.den : Int) := by have := G.den_pos; omega
  have h256d : 256 * (G.den : Int) ≤ (A4 : Int) * (G.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hA4) (by omega)
  omega

private theorem qrat_8192z_le_2a4 (A4 : Nat) (Z : QRat)
    (h : QRat.ofNat 8192 * Z ≤ QRat.ofNat A4 + QRat.ofNat A4) : QRat.ofNat 4096 * Z ≤ QRat.ofNat A4 := by
  change (8192 * Z.num) * 1 ≤ ((A4 : Int) * 1 + (A4 : Int) * 1) * ((1 * Z.den : Nat) : Int) at h
  change (4096 * Z.num) * 1 ≤ (A4 : Int) * ((1 * Z.den : Nat) : Int)
  simp only [Int.mul_one, Nat.one_mul, Int.add_mul] at h ⊢; omega

private theorem qrat_2a0_le_4096w_plus_a0 (A0 : Nat) (W0 : QRat)
    (h : QRat.ofNat (2 * A0) ≤ QRat.ofNat 4096 * W0 + QRat.ofNat A0) :
    QRat.ofNat A0 ≤ QRat.ofNat 4096 * W0 := by
  change ((2 * A0 : Nat) : Int) * ((1 * W0.den * 1 : Nat) : Int) ≤
         ((4096 * W0.num) * 1 + (A0 : Int) * ((1 * W0.den : Nat) : Int)) * 1 at h
  change (A0 : Int) * ((1 * W0.den : Nat) : Int) ≤ (4096 * W0.num) * 1
  simp only [Int.natCast_mul, Int.mul_one, Nat.one_mul, Nat.mul_one] at h ⊢
  grind

private theorem qg_ofQRat_conj (r : QRat) : (QGauss.ofQRat r).conj ≈g QGauss.ofQRat r :=
  ⟨QRat.eqv_refl r, by unfold QGauss.ofQRat QGauss.conj QRat.eqv; change (-0) * 1 = 0 * 1; decide⟩

private theorem qg_ofInt_add (a b : Int) :
    QGauss.ofQRat (QRat.ofInt a) + QGauss.ofQRat (QRat.ofInt b) ≈g QGauss.ofQRat (QRat.ofInt (a + b)) :=
  ⟨by unfold QGauss.ofQRat QRat.ofInt QRat.eqv; change (a * 1 + b * 1) * 1 = (a + b) * 1; simp,
   by unfold QGauss.ofQRat QRat.ofInt QRat.eqv; change (0 * 1 + 0 * 1) * 1 = 0 * 1; decide⟩

private theorem qg_ofInt_mul_ofNat (a : Int) (m : Nat) :
    QGauss.ofQRat (QRat.ofInt a) * QGauss.ofQRat (QRat.ofNat m) ≈g QGauss.ofQRat (QRat.ofInt ((m : Int) * a)) :=
  ⟨by unfold QGauss.ofQRat QRat.ofInt QRat.ofNat QRat.eqv
      change (a * (m : Int) * 1 + -(0 * 0) * 1) * 1 = ((m : Int) * a) * 1; simp [Int.mul_comm],
   by unfold QGauss.ofQRat QRat.ofInt QRat.ofNat QRat.eqv
      change (a * 0 * 1 + 0 * (m : Int) * 1) * 1 = 0 * 1; simp⟩

private theorem qg_zero_normSq : QGauss.zero.normSq ≈q 0 := by
  unfold QGauss.zero QGauss.normSq QRat.eqv; decide

private theorem qg_mul_conj_one {v : QGauss} (hv : v.normSq ≈q 1) : v * v.conj ≈g QGauss.one :=
  QGaussExtra.eqv_trans (mul_conj_self_eqv v) ⟨hv, QRat.eqv_refl 0⟩

private theorem qg_unit_cancel (u v : QGauss) (hv : v.normSq ≈q 1) : (u * v) * v.conj ≈g u :=
  QGaussExtra.eqv_trans (mul_assoc_eqv u v v.conj)
    (QGaussExtra.eqv_trans (eqv_mul_congr (eqv_refl u) (qg_mul_conj_one hv)) (mul_one_eqv u))

private theorem gsum_zero_eqv (n : Nat) : gsum (fun _ : Fin n => QGauss.zero) ≈g QGauss.zero := by
  constructor
  · rw [gsum_re]; exact qsum_zero
  · rw [gsum_im]; exact qsum_zero

private theorem qg_conj_sub_one_normSq (z : QGauss) : (z.conj - QGauss.one).normSq ≈q (z - QGauss.one).normSq := by
  have h1 : (z - QGauss.one).conj ≈g z.conj - QGauss.one := by
    constructor
    · exact QRat.eqv_refl _
    · unfold QGauss.conj QGauss.one QRat.eqv
      change (-(z.im.num * 1 + (-0) * (z.im.den : Int))) * ((z.im.den * 1 : Nat) : Int) =
             ((-z.im.num) * 1 + (-0) * (z.im.den : Int)) * ((z.im.den * 1 : Nat) : Int)
      simp
  exact QRat.eqv_trans (QGauss.normSq_congr (eqv_symm h1)) (QGauss.normSq_conj _)

private theorem qg_ofInt_normSq_le (g : Int) (N : Nat) (habs : g.natAbs ≤ N) :
    (QGauss.ofQRat (QRat.ofInt g)).normSq ≤ QRat.ofNat (N * N) := by
  have h1 : g.natAbs * g.natAbs ≤ N * N := Nat.mul_le_mul habs habs
  have h2 : g * g = ((g.natAbs * g.natAbs : Nat) : Int) := by
    by_cases h : 0 ≤ g
    · have : (g.natAbs : Int) = g := by omega
      rw [Int.natCast_mul, this]
    · have : (g.natAbs : Int) = -g := by omega
      rw [Int.natCast_mul, this, Int.neg_mul_neg]
  change (g * g * 1 + 0 * 0 * 1) * 1 ≤ ((N * N : Nat) : Int) * 1
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; rw [h2]; exact Int.ofNat_le.mpr h1

/-- Helper: if `x.normSq ≤ B^2`, then `|x.re| ≤ B` and `|x.im| ≤ B` (for `B ≥ 0`)! -/
theorem re_abs_le_of_normSq_le {z : QGauss} {B : QRat} (hB : (0 : QRat) ≤ B)
    (h : z.normSq ≤ B * B) : z.re.abs ≤ B := by
  have hre2 : z.re * z.re ≤ B * B := by
    have h1 := QRat.add_le_add (QRat.le_refl (z.re * z.re)) (QRat.sq_nonneg z.im)
    exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm (QRat.add_zero_eqv _))) (QRat.le_trans h1 h)
  have habs2 : z.re.abs * z.re.abs ≤ B * B :=
    QRat.le_of_eqv_left (QRat.abs_sq_eqv z.re) hre2
  rcases QRat.le_total z.re.abs B with hle | hge
  · exact hle
  · -- If `B ≤ |z.re|`, then `|z.re|^2 ≤ B^2` forces `|z.re| ≈q B`!
    by_cases hlt : B < z.re.abs
    · exfalso
      have h1 : B * B < B * z.re.abs := by
        by_cases hB0 : B ≈q 0
        · have hpos : (0 : QRat) < z.re.abs := QRat.lt_of_le_of_lt (QRat.le_of_eqv (QRat.eqv_symm hB0)) hlt
          have hsqpos : (0 : QRat) < z.re.abs * z.re.abs := QRat.mul_pos hpos hpos
          have hB20 : B * B ≈q 0 := QRat.eqv_trans (QRat.eqv_mul_congr hB0 hB0) (QRat.mul_zero_eqv 0)
          have := QRat.lt_of_lt_of_le hsqpos (QRat.le_trans habs2 (QRat.le_of_eqv hB20))
          exact absurd this (QRat.not_lt_of_le (QRat.le_refl 0))
        · have hBpos : (0 : QRat) < B := by
            rw [QRat.zero_le_iff] at hB; rw [QRat.zero_lt_iff]
            have hne : B.num ≠ 0 := fun h0 => hB0 (by unfold QRat.eqv; change B.num * 1 = 0 * (B.den : Int); rw [h0]; simp)
            omega
          exact QRat.mul_lt_mul_of_pos_left hBpos hlt
      have h2 : B * z.re.abs < z.re.abs * z.re.abs := by
        have hpos : (0 : QRat) < z.re.abs := QRat.lt_of_le_of_lt hB hlt
        exact QRat.lt_of_le_of_lt (QRat.le_of_eqv (QRat.mul_comm_eqv B _))
          (QRat.lt_of_lt_of_le (QRat.mul_lt_mul_of_pos_left hpos hlt) (QRat.le_of_eqv (QRat.mul_comm_eqv _ _)))
      exact absurd (QRat.lt_of_le_of_lt habs2 (qrat_lt_trans h1 h2)) (QRat.not_lt_of_le (QRat.le_refl _))
    · rcases QRat.le_total z.re.abs B with h1 | h2
      · exact h1
      · change z.re.abs.num * (B.den : Int) ≤ B.num * (z.re.abs.den : Int)
        change ¬ (B.num * (z.re.abs.den : Int) < z.re.abs.num * (B.den : Int)) at hlt
        omega

/-- Helper: `gsum` over `Fin N` with `Fin N` indicator sum bounded by `L1` norm:
    `|(∑_{x < N} (c x : QRat) * ω_x)|^2 ≤ 2 * (∑_{x < N} |c x|)^2` when `|ω_x|^2 = 1`! -/
theorem normSq_gsum_real_unit_le {n : Nat} (c : Fin n → Int) (w : Fin n → QGauss)
    (hw : ∀ i, (w i).normSq ≈q 1) :
    (gsum (fun i => QGauss.ofQRat (QRat.ofInt (c i)) * w i)).normSq ≤
    QRat.ofNat 2 * (QRat.ofNat (natSum (fun i => (c i).natAbs)) *
                    QRat.ofNat (natSum (fun i => (c i).natAbs))) := by
  let S := natSum (fun i => (c i).natAbs)
  have h1 : ∀ i, (w i).re.abs ≤ (1 : QRat) ∧ (w i).im.abs ≤ (1 : QRat) := by
    intro i
    have hle : (w i).normSq ≤ (1 : QRat) * 1 :=
      QRat.le_of_eqv (QRat.eqv_trans (hw i) (QRat.eqv_symm (QRat.mul_one_eqv 1)))
    have hre := re_abs_le_of_normSq_le (by rw [QRat.zero_le_iff]; decide) hle
    have him : (w i).im.abs ≤ (1 : QRat) := by
      let wi' : QGauss := ⟨(w i).im, (w i).re⟩
      have hn' : wi'.normSq ≤ (1 : QRat) * 1 := by
        have hcomm : wi'.normSq ≈q (w i).normSq := QRat.add_comm_eqv _ _
        exact QRat.le_of_eqv_left hcomm hle
      exact re_abs_le_of_normSq_le (by rw [QRat.zero_le_iff]; decide) hn'
    exact ⟨hre, him⟩
  have hbound_coord (f : Fin n → QRat) (hf : ∀ i, (f i).abs ≤ (1 : QRat)) :
      (qsum (fun i => QRat.ofInt (c i) * f i)).abs ≤ QRat.ofNat S := by
    have hle_pt (i : Fin n) :
        -(QRat.ofNat (c i).natAbs) ≤ QRat.ofInt (c i) * f i ∧
        QRat.ofInt (c i) * f i ≤ QRat.ofNat (c i).natAbs := by
      have hfi := (QRat.abs_le_iff (f i) 1).mp (hf i)
      have hnn : (0 : QRat) ≤ QRat.ofNat (c i).natAbs := by rw [QRat.zero_le_iff]; exact Int.natCast_nonneg _
      have hm1 := QRat.mul_le_mul_of_nonneg_left hnn hfi.1
      have hm2 := QRat.mul_le_mul_of_nonneg_left hnn hfi.2
      by_cases hc : (0 : Int) ≤ c i
      · have heq : QRat.ofInt (c i) = QRat.ofNat (c i).natAbs := by
          unfold QRat.ofInt QRat.ofNat; congr 1; omega
        rw [heq]
        have hneg : QRat.ofNat (c i).natAbs * (-(1 : QRat)) ≈q -(QRat.ofNat (c i).natAbs) := by
          unfold QRat.ofNat QRat.eqv; change ((c i).natAbs : Int) * (-1) * 1 = (-((c i).natAbs : Int)) * 1; omega
        exact ⟨QRat.le_of_eqv_left (QRat.eqv_symm hneg) hm1,
               QRat.le_trans hm2 (QRat.le_of_eqv (QRat.mul_one_eqv _))⟩
      · have heq : QRat.ofInt (c i) ≈q -(QRat.ofNat (c i).natAbs) := by
          unfold QRat.ofInt QRat.ofNat QRat.eqv; change c i * 1 = (-((c i).natAbs : Int)) * 1; omega
        have hprod : QRat.ofInt (c i) * f i ≈q -(QRat.ofNat (c i).natAbs * f i) := by
          have h1' := QRat.eqv_mul_congr heq (QRat.eqv_refl (f i))
          have h2' : (-(QRat.ofNat (c i).natAbs)) * f i ≈q -(QRat.ofNat (c i).natAbs * f i) := by
            unfold QRat.eqv; change (-((c i).natAbs : Int)) * (f i).num * ((1 * (f i).den : Nat) : Int) =
              (-(((c i).natAbs : Int) * (f i).num)) * ((1 * (f i).den : Nat) : Int); rw [Int.neg_mul]
          exact QRat.eqv_trans h1' h2'
        have hneg : QRat.ofNat (c i).natAbs * (-(1 : QRat)) ≈q -(QRat.ofNat (c i).natAbs) := by
          unfold QRat.ofNat QRat.eqv; change ((c i).natAbs : Int) * (-1) * 1 = (-((c i).natAbs : Int)) * 1; omega
        have hnn_neg (x : QRat) : -(-x) ≈q x := by
          unfold QRat.eqv; change (-(-x.num)) * (x.den : Int) = x.num * (x.den : Int); rw [Int.neg_neg]
        refine ⟨?_, ?_⟩
        · exact QRat.le_of_eqv_right hprod
            (QRat.neg_le_neg (QRat.le_trans hm2 (QRat.le_of_eqv (QRat.mul_one_eqv _))))
        · exact QRat.le_of_eqv_left hprod
            (QRat.le_trans (QRat.neg_le_neg (QRat.le_of_eqv_left (QRat.eqv_symm hneg) hm1))
              (QRat.le_of_eqv (hnn_neg _)))
    have hsum_nat : qsum (fun i => QRat.ofNat (c i).natAbs) ≈q QRat.ofNat S := by
      dsimp only [S]
      induction n with
      | zero => exact QRat.eqv_refl 0
      | succ n ihn =>
        simp only [qsum, natSum]
        exact QRat.eqv_trans (QRat.eqv_add_congr (ihn (fun i => c i.castSucc) (fun i => w i.castSucc)
          (fun i => hw i.castSucc) (fun i => h1 i.castSucc) (fun i => f i.castSucc) (fun i => hf i.castSucc)
          (fun i => hle_pt i.castSucc)) (QRat.eqv_refl _))
          (QRat.eqv_symm (QRat.ofNat_add_eqv _ _))
    have hsum_neg : qsum (fun i => -(QRat.ofNat (c i).natAbs)) ≈q -(QRat.ofNat S) := by
      have hneg_sum : ∀ m (g : Fin m → QRat), qsum (fun i => -g i) ≈q -(qsum g) := by
        intro m g; induction m with
        | zero => unfold qsum QRat.eqv; decide
        | succ m ihm =>
          simp only [qsum]
          have hna (a b : QRat) : -a + -b ≈q -(a + b) := by
            unfold QRat.eqv
            change ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int) =
                   (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int)
            congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
          exact QRat.eqv_trans (QRat.eqv_add_congr (ihm (fun i => g i.castSucc)) (QRat.eqv_refl _)) (hna _ _)
      exact QRat.eqv_trans (hneg_sum n _) (QRat.eqv_neg_congr hsum_nat)
    exact (QRat.abs_le_iff _ _).mpr
      ⟨QRat.le_of_eqv_left (QRat.eqv_symm hsum_neg) (qsum_le_qsum (fun i => (hle_pt i).1)),
       QRat.le_trans (qsum_le_qsum (fun i => (hle_pt i).2)) (QRat.le_of_eqv hsum_nat)⟩
  have hre_eq : (gsum (fun i => QGauss.ofQRat (QRat.ofInt (c i)) * w i)).re ≈q
                qsum (fun i => QRat.ofInt (c i) * (w i).re) := by
    rw [gsum_re]
    exact qsum_congr (fun i => by
      change QRat.ofInt (c i) * (w i).re - 0 * (w i).im ≈q QRat.ofInt (c i) * (w i).re
      have h0 : -(0 * (w i).im) ≈q 0 := QRat.eqv_trans (QRat.eqv_neg_congr (QRat.zero_mul_eqv _)) (by unfold QRat.eqv; decide)
      exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h0) (QRat.add_zero_eqv _))
  have him_eq : (gsum (fun i => QGauss.ofQRat (QRat.ofInt (c i)) * w i)).im ≈q
                qsum (fun i => QRat.ofInt (c i) * (w i).im) := by
    rw [gsum_im]
    exact qsum_congr (fun i => by
      change QRat.ofInt (c i) * (w i).im + 0 * (w i).re ≈q QRat.ofInt (c i) * (w i).im
      exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.zero_mul_eqv _)) (QRat.add_zero_eqv _))
  have hre_le := hbound_coord (fun i => (w i).re) (fun i => (h1 i).1)
  have him_le := hbound_coord (fun i => (w i).im) (fun i => (h1 i).2)
  have hsq_le (x : QRat) (hx : x.abs ≤ QRat.ofNat S) : x * x ≤ QRat.ofNat S * QRat.ofNat S :=
    QRat.le_of_eqv_left (QRat.eqv_symm (QRat.abs_sq_eqv x))
      (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QRat.abs_nonneg x) hx)
        (QRat.mul_le_mul_of_nonneg_right (by rw [QRat.zero_le_iff]; exact Int.natCast_nonneg S) hx))
  have hadd := QRat.add_le_add
    (QRat.le_of_eqv_left (QRat.eqv_mul_congr hre_eq hre_eq) (hsq_le _ hre_le))
    (QRat.le_of_eqv_left (QRat.eqv_mul_congr him_eq him_eq) (hsq_le _ him_le))
  have h2eq : QRat.ofNat S * QRat.ofNat S + QRat.ofNat S * QRat.ofNat S ≈q
              QRat.ofNat 2 * (QRat.ofNat S * QRat.ofNat S) := by
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_symm (QRat.one_mul_eqv _))
      (QRat.eqv_symm (QRat.one_mul_eqv _))) ?_
    refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_mul_eqv 1 1 _)) ?_
    exact QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_add_eqv 1 1)) (QRat.eqv_refl _)
  exact QRat.le_trans hadd (QRat.le_of_eqv h2eq)

private theorem qg_normSq_mul_unit {a u : QGauss} (hu : u.normSq ≈q 1) :
    (a * u).normSq ≈q a.normSq :=
  QRat.eqv_trans (QGauss.normSq_mul a u)
    (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl a.normSq) hu) (QRat.mul_one_eqv a.normSq))

/-- **Exact Same-Parity Balanced-Function Roth Density Increment Step (`roth_density_increment_step`):**
    Given any 3-AP-free `A : Fin N → Bool` with `N ≤ D * natCount A` (`D ≥ 1`) and
    `Nat.sqrt N ≥ 4096 * D * D * 2` (so `L = Nat.sqrt N / (4096 * D * D) ≥ 2`),
    there exists a 3-AP-free subset `A' : Fin L → Bool` satisfying
    `256 * N * N * natCount A' ≥ 256 * L * N * natCount A + L * natCount A * natCount A`,
    i.e., `α' ≥ α + α^2 / 256`! -/
theorem roth_density_increment_step (N D : Nat) (hD : 1 ≤ D)
    (hN_big : 8192 * D * D ≤ Nat.sqrt N)
    (A : Fin N → Bool) (hfree : Is3APFreeNat A)
    (hdens : N ≤ D * natCount A) :
    let L := Nat.sqrt N / (4096 * D * D)
    ∃ A' : Fin L → Bool, Is3APFreeNat A' ∧
      256 * N * N * natCount A' ≥ 256 * L * N * natCount A + L * natCount A * natCount A := by
  intro L
  let a := natCount A
  have ha_le : a ≤ N := natCount_le A
  have hsN_sq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hN_ge : 8192 * D * D * (8192 * D * D) ≤ N :=
    Nat.le_trans (Nat.mul_le_mul hN_big hN_big) hsN_sq
  have hN_pos : 0 < N := by
    have h1 : 0 < 8192 * D * D := by
      have : 0 < D * D := Nat.mul_pos (by omega) (by omega); rw [Nat.mul_assoc]; omega
    exact Nat.lt_of_lt_of_le (Nat.mul_pos h1 h1) hN_ge
  have ha_pos : 0 < a := by
    by_cases h0 : a = 0
    · dsimp only [a] at h0; rw [h0, Nat.mul_zero] at hdens; omega
    · omega
  have hL_ge2 : 2 ≤ L := by
    dsimp only [L]
    have hpos4 : 0 < 4096 * D * D := by
      have : 0 < D * D := Nat.mul_pos (by omega) (by omega); rw [Nat.mul_assoc]; omega
    have hdm := Nat.div_add_mod (Nat.sqrt N) (4096 * D * D)
    have hrm := Nat.mod_lt (Nat.sqrt N) hpos4
    have h84 : 8192 * D * D = 2 * (4096 * D * D) := by grind
    by_cases hlt : Nat.sqrt N / (4096 * D * D) < 2
    · have h1 : (4096 * D * D) * (Nat.sqrt N / (4096 * D * D)) ≤ (4096 * D * D) * 1 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  -- Step 1: Same-parity split `A = A_even ⊔ A_odd`; pick larger half `B ⊆ A` with `2 * |B| ≥ a`!
  let Aeven (x : Fin N) : Bool := A x && decide (x.val % 2 = 0)
  let Aodd (x : Fin N) : Bool := A x && decide (x.val % 2 = 1)
  have hsplit_par : natCount Aeven + natCount Aodd = a := by
    dsimp only [a, natCount]
    rw [← natSum_add]
    exact natSum_congr (fun x => by
      dsimp only [Aeven, Aodd]
      by_cases hAx : A x = true
      · simp only [hAx, Bool.true_and]
        by_cases hp : x.val % 2 = 0
        · simp [hp]
        · have h1 : x.val % 2 = 1 := by omega
          simp [h1]
      · have hAf : A x = false := by cases h : A x with | false => rfl | true => exact absurd h hAx
        simp [hAf])
  let parBit : Nat := if natCount Aodd ≤ natCount Aeven then 0 else 1
  let B (x : Fin N) : Bool := A x && decide (x.val % 2 = parBit)
  let b := natCount B
  have h2b_ge_a : a ≤ 2 * b := by
    dsimp only [b, B, parBit]
    split
    · change a ≤ 2 * natCount Aeven; omega
    · change a ≤ 2 * natCount Aodd; omega
  have hb_le_a : b ≤ a := by
    dsimp only [b, a, natCount]
    exact natSum_le (fun x => by
      dsimp only [B]
      have hbool : ∀ b1 b2 : Bool, (if (b1 && b2) = true then 1 else 0) ≤ (if b1 = true then 1 else 0) := by decide
      exact hbool (A x) _)
  have hb_pos : 0 < b := by omega
  have hB_sub : ∀ x : Fin N, B x = true → A x = true := by
    intro x hx; dsimp only [B] at hx; exact (Bool.and_eq_true _ _).mp hx |>.1
  have hB_par : ∀ x : Fin N, B x = true → x.val % 2 = parBit := by
    intro x hx; dsimp only [B] at hx; exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hx).2
  -- Step 2: Balanced integer function `G(y) = N * 1_A(y) - a` (`∑_{y < N} G(y) = 0` EXACTLY!).
  let G (y : Fin N) : Int := if A y then (N : Int) - (a : Int) else -(a : Int)
  have hG_sum0 : intSum G = 0 := by
    have h1 : intSum G = (N : Int) * (a : Int) - (N : Int) * (a : Int) := by
      have hrew : ∀ y : Fin N, G y = (N : Int) * ((if A y then 1 else 0 : Nat) : Int) - (a : Int) := by
        intro y; dsimp only [G]; cases A y <;> simp
      rw [intSum_congr hrew, intSum_sub, intSum_mul_left, intSum_ofNat, intSum_const]; rfl
    omega
  have hG_abs (y : Fin N) : (G y).natAbs ≤ N := by
    dsimp only [G]
    by_cases hAy : A y = true
    · simp only [hAy]; omega
    · simp only [hAy]; omega
  -- Exact 3-AP-free balance identity:
  -- `T := ∑_{x, z : Fin N} ∑_{y : Fin N} (if B x ∧ B z ∧ x + z = 2 y then G y else 0) = N * b - a * b^2`!
  let T : Int := intSum (fun x : Fin N => intSum (fun z : Fin N =>
    intSum (fun y : Fin N => if B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val then G y else 0)))
  have hT_eq : T = (N : Int) * (b : Int) - (a : Int) * ((b : Int) * (b : Int)) := by
    -- For each `x, z ∈ B`: since `x % 2 = z % 2`, `mid = (x + z) / 2 < N` is the UNIQUE `y` with `x + z = 2 y`!
    -- And `A mid = true ↔ x = z` (because `A` is 3-AP-free)!
    have hinner (x z : Fin N) :
        intSum (fun y : Fin N => if B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val then G y else 0) =
        if B x = true ∧ B z = true then (if x = z then (N : Int) - (a : Int) else -(a : Int)) else 0 := by
      by_cases hxz : B x = true ∧ B z = true
      · simp only [hxz, true_and, ↓reduceIte]
        have hpx := hB_par x hxz.1
        have hpz := hB_par z hxz.2
        have hev : (x.val + z.val) % 2 = 0 := by omega
        have hmid_lt : (x.val + z.val) / 2 < N := by have := x.isLt; have := z.isLt; omega
        let mid : Fin N := ⟨(x.val + z.val) / 2, hmid_lt⟩
        have hmid_eq : x.val + z.val = 2 * mid.val := by dsimp only [mid]; omega
        -- Collapse sum over `y : Fin N` to single term `y = mid`!
        have hsing : ∀ (m : Nat) (k : Fin m) (val : Int),
            intSum (fun i : Fin m => if i = k then val else 0) = val := by
          intro m k val
          have h1 : ∀ i : Fin m, (if i = k then val else 0) = val * ((if i = k then 1 else 0 : Nat) : Int) := by
            intro i; split <;> simp
          rw [intSum_congr h1, intSum_mul_left, intSum_ofNat, natSum_indicator_single k, Int.natCast_one, Int.mul_one]
        have hcongr : intSum (fun y : Fin N => if x.val + z.val = 2 * y.val then G y else 0) =
                      intSum (fun y : Fin N => if y = mid then G mid else 0) :=
          intSum_congr (fun y => by
            by_cases hy : y = mid
            · subst hy; simp only [hmid_eq, ↓reduceIte]
            · have hne : x.val + z.val ≠ 2 * y.val := by
                intro heq; apply hy; apply Fin.ext; dsimp only [mid]; omega
              simp only [hy, hne, ↓reduceIte])
        rw [hcongr, hsing N mid (G mid)]
        dsimp only [G]
        by_cases heqx : x = z
        · subst heqx
          have hm : mid = x := Fin.ext (by dsimp only [mid]; omega)
          rw [hm, hB_sub x hxz.1]; simp
        · have hne_val : x.val ≠ z.val := fun h => heqx (Fin.ext h)
          have hnotA : A mid = false := by
            cases hA : A mid with
            | false => rfl
            | true =>
              exfalso
              by_cases hlt : x.val < z.val
              · exact hfree x mid z (by dsimp only [mid]; omega) (by dsimp only [mid]; omega) hmid_eq
                  ⟨hB_sub x hxz.1, hA, hB_sub z hxz.2⟩
              · exact hfree z mid x (by dsimp only [mid]; omega) (by dsimp only [mid]; omega) (by omega)
                  ⟨hB_sub z hxz.2, hA, hB_sub x hxz.1⟩
          simp [heqx, hnotA]
      · simp only [hxz, ↓reduceIte]
        have hc : intSum (fun y : Fin N => if B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val then G y else 0) =
                  intSum (fun _ : Fin N => (0 : Int)) :=
          intSum_congr (fun y => by
            have hnot : ¬ (B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val) := fun h => hxz ⟨h.1, h.2.1⟩
            simp only [hnot, ↓reduceIte])
        rw [hc, intSum_const, Int.mul_zero]
    dsimp only [T]
    rw [intSum_congr (fun x => intSum_congr (fun z => hinner x z))]
    have hsplit_xz (x z : Fin N) :
        (if B x = true ∧ B z = true then (if x = z then (N : Int) - (a : Int) else -(a : Int)) else 0) =
        (if B x = true ∧ x = z then (N : Int) else 0) -
        (a : Int) * (((if B x then 1 else 0 : Nat) : Int) * ((if B z then 1 else 0 : Nat) : Int)) := by
      have hBx_c : B x = true ∨ B x = false := by cases B x <;> simp
      have hBz_c : B z = true ∨ B z = false := by cases B z <;> simp
      rcases hBx_c with hBx | hBx <;> rcases hBz_c with hBz | hBz <;> by_cases heq : x = z
      · simp [hBz, heq]
      · simp [hBx, hBz, heq]
      · subst heq; rw [hBx] at hBz; exact Bool.noConfusion hBz
      · simp [hBx, hBz, heq]
      · subst heq; rw [hBx] at hBz; exact Bool.noConfusion hBz
      · simp [hBx, hBz]
      · simp [hBx, hBz]
      · simp [hBx, hBz]
    rw [intSum_congr (fun x => intSum_congr (fun z => hsplit_xz x z))]
    rw [intSum_congr (fun x => intSum_sub _ _), intSum_sub]
    have hdiag : intSum (fun x : Fin N => intSum (fun z : Fin N => if B x = true ∧ x = z then (N : Int) else 0)) =
                 (N : Int) * (b : Int) := by
      have hsing : ∀ (m : Nat) (k : Fin m) (val : Int),
          intSum (fun i : Fin m => if k = i then val else 0) = val := by
        intro m k val
        have h1 : ∀ i : Fin m, (if k = i then val else 0) = val * ((if i = k then 1 else 0 : Nat) : Int) := by
          intro i; by_cases h : i = k; · subst h; simp
          · have h' : k ≠ i := fun he => h he.symm; simp [h, h']
        rw [intSum_congr h1, intSum_mul_left, intSum_ofNat, natSum_indicator_single k, Int.natCast_one, Int.mul_one]
      have hin (x : Fin N) :
          intSum (fun z : Fin N => if B x = true ∧ x = z then (N : Int) else 0) =
          (N : Int) * ((if B x then 1 else 0 : Nat) : Int) := by
        cases hBx : B x with
        | false =>
          simp only [Bool.false_eq_true, false_and, ↓reduceIte, Int.natCast_zero, Int.mul_zero]
          rw [intSum_const, Int.mul_zero]
        | true =>
          simp only [true_and, ↓reduceIte, Int.natCast_one, Int.mul_one]
          exact hsing N x (N : Int)
      rw [intSum_congr hin, intSum_mul_left, intSum_ofNat]; rfl
    have hprod : intSum (fun x : Fin N => intSum (fun z : Fin N =>
        (a : Int) * (((if B x then 1 else 0 : Nat) : Int) * ((if B z then 1 else 0 : Nat) : Int)))) =
        (a : Int) * ((b : Int) * (b : Int)) := by
      have h1 (x : Fin N) :
          intSum (fun z : Fin N => (a : Int) * (((if B x then 1 else 0 : Nat) : Int) * ((if B z then 1 else 0 : Nat) : Int))) =
          ((a : Int) * ((if B x then 1 else 0 : Nat) : Int)) * (b : Int) := by
        have hc : intSum (fun z : Fin N => (a : Int) * (((if B x then 1 else 0 : Nat) : Int) * ((if B z then 1 else 0 : Nat) : Int))) =
                  intSum (fun z : Fin N => ((a : Int) * ((if B x then 1 else 0 : Nat) : Int)) * ((if B z then 1 else 0 : Nat) : Int)) :=
          intSum_congr (fun z => (Int.mul_assoc (a : Int) ((if B x then 1 else 0 : Nat) : Int) ((if B z then 1 else 0 : Nat) : Int)).symm)
        rw [hc, intSum_mul_left, intSum_ofNat]; rfl
      rw [intSum_congr h1]
      have h2 := intSum_congr (fun x : Fin N => Int.mul_comm ((a : Int) * ((if B x then 1 else 0 : Nat) : Int)) (b : Int))
      rw [h2, intSum_mul_left, intSum_mul_left, intSum_ofNat]
      dsimp only [b, natCount]; ac_rfl
    rw [hdiag, hprod]
  -- Lower bound `-T = a * b^2 - N * b ≥ (1/2) * a * b^2` (since `a * b ≥ 2 * N` because `a^2 ≥ N^2/D^2 ≥ 4 * N`!)
  have hnegT_ge : (a : Int) * ((b : Int) * (b : Int)) ≤ 2 * (-T) := by
    have h4N_le_a2 : 4 * N ≤ a * a := by
      -- `N ≤ D * a` ⇒ `N^2 ≤ D^2 * a^2`; also `4 * D^2 ≤ N` ⇒ `4 * N * D^2 ≤ N^2 ≤ D^2 * a^2`!
      have hD2_pos : 0 < D * D := Nat.mul_pos (by omega) (by omega)
      have h4D2_le_N : 4 * (D * D) ≤ N := by
        have h1 : 4 * (D * D) ≤ 8192 * D * D := by rw [Nat.mul_assoc 8192]; omega
        have h2 : 8192 * D * D ≤ 8192 * D * D * (8192 * D * D) :=
          Nat.le_mul_of_pos_right _ (by rw [Nat.mul_assoc]; omega)
        exact Nat.le_trans h1 (Nat.le_trans h2 hN_ge)
      have h1 : (4 * N) * (D * D) ≤ (a * a) * (D * D) := by
        calc (4 * N) * (D * D) = N * (4 * (D * D)) := by ac_rfl
          _ ≤ N * N := Nat.mul_le_mul_left N h4D2_le_N
          _ ≤ (D * a) * (D * a) := Nat.mul_le_mul hdens hdens
          _ = (a * a) * (D * D) := by ac_rfl
      exact Nat.le_of_mul_le_mul_right h1 hD2_pos
    have h2N_le_ab : 2 * N ≤ a * b := by
      have h1 : 4 * N ≤ 2 * (a * b) := by
        calc 4 * N ≤ a * a := h4N_le_a2
          _ ≤ a * (2 * b) := Nat.mul_le_mul_left a h2b_ge_a
          _ = 2 * (a * b) := by ac_rfl
      omega
    have h2Nb_le : 2 * (N * b) ≤ a * (b * b) := by
      calc 2 * (N * b) = (2 * N) * b := by ac_rfl
        _ ≤ (a * b) * b := Nat.mul_le_mul_right b h2N_le_ab
        _ = a * (b * b) := by ac_rfl
    have h2Nb_int : 2 * ((N : Int) * (b : Int)) ≤ (a : Int) * ((b : Int) * (b : Int)) := by
      exact_mod_cast h2Nb_le
    rw [hT_eq]; omega
  -- Step 3: Choose `M = 2^m ∈ [2 * N, 4 * N)` and construct exact unit-circle `2^m`-th root `ω ∈ QGauss`!
  let m := Nat.log2 (2 * N) + 1
  let M := 2 ^ m
  have hm2 : 2 ≤ m := by
    have h2N : 2 ≤ 2 * N := by omega
    have hlog1 : 1 ≤ Nat.log2 (2 * N) := (Nat.le_log2 (by omega)).mpr (by omega)
    dsimp only [m]; omega
  have h2N_lt_M : 2 * N < M := by dsimp only [M, m]; exact Nat.lt_log2_self
  have hM_le_4N : M ≤ 4 * N := by
    have hle : 2 ^ Nat.log2 (2 * N) ≤ 2 * N := Nat.log2_self_le (by omega)
    dsimp only [M, m]; rw [Nat.pow_succ]; omega
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  -- Pick precision `K := 1024 * M^14` so EVERY Fourier approximation error is `< 1 / (64 * M^2)`!
  let M2 := M * M
  let M4 := M2 * M2
  let M8 := M4 * M4
  let M12 := M8 * M4
  let K : Nat := 1024 * M12 * M2
  have hM2_pos : 0 < M2 := Nat.mul_pos hMpos hMpos
  have hM4_pos : 0 < M4 := Nat.mul_pos hM2_pos hM2_pos
  have hM8_pos : 0 < M8 := Nat.mul_pos hM4_pos hM4_pos
  have hM12_pos : 0 < M12 := Nat.mul_pos hM8_pos hM4_pos
  have hK_pos : 0 < K := Nat.mul_pos (Nat.mul_pos (by omega) hM12_pos) hM2_pos
  have hK_ge_M2 : M * M ≤ K := by
    dsimp only [K, M2]
    have h1 : 1 ≤ 1024 * M12 := by omega
    have := Nat.mul_le_mul_right (M * M) h1; simpa using this
  rcases exists_qgauss_root_2pow m hm2 K hK_pos with ⟨ω, hω_norm, hω_half, hω_step⟩
  have hM_even : 2 ∣ M := by
    dsimp only [M]; have : m = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact ⟨2 ^ (m - 1), by ac_rfl⟩
  have hMhalf : M / 2 = 2 ^ (m - 1) := by
    dsimp only [M]
    have : m = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.mul_div_cancel _ (by omega)
  have hω_per : (ω.pow M - QGauss.one).normSq ≤ QRat.mkFrac 4 K hK_pos :=
    root_period_err hK_pos hω_norm hM_even (hMhalf.symm ▸ hω_half)
  -- Step 4: Define Fourier transforms `Bhat(r)` and `Ghat(r)` for any `r : Nat`!
  let Bhat (r : Nat) : QGauss :=
    gsum (fun x : Fin N => if B x then ω.pow (r * x.val) else QGauss.zero)
  let Ghat (r : Nat) : QGauss :=
    gsum (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * ω.pow (r * y.val))
  -- Key Fourier lemmas:
  -- (4a) Periodicity of `Ghat`: `|Ghat(r + M) - Ghat(r)|^2 ≤ 4 * N^6 / K`!
  have hGhat_shift (r : Nat) :
      (Ghat (r + M) - Ghat r).normSq ≤ QRat.mkFrac (4 * (N * N * (N * N) * (N * N))) K hK_pos := by
    have hdiff : Ghat (r + M) - Ghat r ≈g
        gsum (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * (ω.pow (r * y.val) * (ω.pow (M * y.val) - QGauss.one))) := by
      refine eqv_trans (eqv_symm (gsum_sub _ _)) (gsum_congr (fun y => ?_))
      have hpow : ω.pow ((r + M) * y.val) ≈g ω.pow (r * y.val) * ω.pow (M * y.val) := by
        rw [Nat.add_mul]; exact pow_add_eqv ω (r * y.val) (M * y.val)
      refine eqv_trans (eqv_symm (mul_sub_eqv _ _ _)) (eqv_mul_congr (eqv_refl _) ?_)
      refine eqv_trans (eqv_sub_congr hpow (eqv_symm (mul_one_eqv _))) ?_
      exact eqv_symm (mul_sub_eqv _ _ _)
    have hcs := QGauss.normSq_gsum_le (fun y : Fin N =>
      QGauss.ofQRat (QRat.ofInt (G y)) * (ω.pow (r * y.val) * (ω.pow (M * y.val) - QGauss.one)))
    have hterm (y : Fin N) :
        (QGauss.ofQRat (QRat.ofInt (G y)) * (ω.pow (r * y.val) * (ω.pow (M * y.val) - QGauss.one))).normSq ≤
        QRat.mkFrac (4 * (N * N * (N * N))) K hK_pos := by
      have hn1 : (QGauss.ofQRat (QRat.ofInt (G y))).normSq ≤ QRat.ofNat (N * N) := by
        have hgy : (G y) * (G y) ≤ ((N * N : Nat) : Int) := by
          have habs := hG_abs y
          have h1 : (G y).natAbs * (G y).natAbs ≤ N * N := Nat.mul_le_mul habs habs
          have h2 : (G y) * (G y) = ((G y).natAbs * (G y).natAbs : Nat) := by
            by_cases h : 0 ≤ G y
            · have : ((G y).natAbs : Int) = G y := by omega
              rw [Int.natCast_mul, this]
            · have : ((G y).natAbs : Int) = -G y := by omega
              rw [Int.natCast_mul, this, Int.neg_mul_neg]
          rw [h2]; exact_mod_cast h1
        change (G y * G y * 1 + 0 * 0 * 1) * 1 ≤ ((N * N : Nat) : Int) * 1
        simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; exact hgy
      have hn2 : (ω.pow (r * y.val)).normSq ≈q 1 := pow_normSq_one hω_norm (r * y.val)
      have hn3 : (ω.pow (M * y.val) - QGauss.one).normSq ≤ QRat.mkFrac (4 * (N * N)) K hK_pos := by
        have hlip := unit_pow_sub_one_le (pow_normSq_one hω_norm M) y.val
        have hyle : y.val * y.val ≤ N * N := Nat.mul_le_mul (Nat.le_of_lt y.isLt) (Nat.le_of_lt y.isLt)
        have h1 := QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr (pow_mul_eqv ω M y.val) (eqv_refl _))) hlip
        have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (y.val * y.val)) hω_per
        have h3 := QRat.mul_le_mul_of_nonneg_right (qrat_mkFrac_nonneg 4 K hK_pos (by omega))
          ((QRat.ofNat_le_iff _ _).mpr hyle)
        have h4 : QRat.ofNat (N * N) * QRat.mkFrac 4 K hK_pos ≈q QRat.mkFrac (4 * (N * N)) K hK_pos := by
          unfold QRat.mkFrac QRat.eqv
          change (((N * N : Nat) : Int) * 4) * (K : Int) = ((4 * (N * N) : Nat) : Int) * ((1 * K : Nat) : Int)
          simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
        exact QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_trans h3 (QRat.le_of_eqv h4)))
      have hmul : (QGauss.ofQRat (QRat.ofInt (G y)) * (ω.pow (r * y.val) * (ω.pow (M * y.val) - QGauss.one))).normSq ≈q
                  (QGauss.ofQRat (QRat.ofInt (G y))).normSq * (ω.pow (M * y.val) - QGauss.one).normSq :=
        QRat.eqv_trans (QGauss.normSq_mul _ _)
          (QRat.eqv_mul_congr (QRat.eqv_refl _)
            (QRat.eqv_trans (QGauss.normSq_mul _ _)
              (QRat.eqv_trans (QRat.eqv_mul_congr hn2 (QRat.eqv_refl _)) (QRat.one_mul_eqv _))))
      have hcomb := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hn3)
        (QRat.mul_le_mul_of_nonneg_right (by change (0 : Int) * (K : Int) ≤ ((4 * (N * N) : Nat) : Int) * 1; omega) hn1)
      have heq : QRat.ofNat (N * N) * QRat.mkFrac (4 * (N * N)) K hK_pos ≈q
                 QRat.mkFrac (4 * (N * N * (N * N))) K hK_pos := by
        unfold QRat.mkFrac QRat.eqv
        change (((N * N : Nat) : Int) * ((4 * (N * N) : Nat) : Int)) * (K : Int) =
               ((4 * (N * N * (N * N)) : Nat) : Int) * ((1 * K : Nat) : Int)
        simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
      exact QRat.le_of_eqv_left hmul (QRat.le_trans hcomb (QRat.le_of_eqv heq))
    have hsum_le := QRat.le_trans (qsum_le_qsum hterm) (QRat.le_of_eqv (qsum_const _))
    have htot := QRat.le_trans (QRat.le_of_eqv_left (QGauss.normSq_congr hdiff) hcs)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum_le)
    have hfin : QRat.ofNat N * (QRat.ofNat N * QRat.mkFrac (4 * (N * N * (N * N))) K hK_pos) ≈q
                QRat.mkFrac (4 * (N * N * (N * N) * (N * N))) K hK_pos := by
      unfold QRat.mkFrac QRat.eqv
      change ((N : Int) * ((N : Int) * ((4 * (N * N * (N * N)) : Nat) : Int))) * (K : Int) =
             ((4 * (N * N * (N * N) * (N * N)) : Nat) : Int) * ((1 * (1 * K) : Nat) : Int)
      simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
    exact QRat.le_trans htot (QRat.le_of_eqv hfin)
  -- (4b) `Ghat 0 ≈g 0` EXACTLY (from `∑ G = 0`), and `|Ghat M|^2 ≤ 4 * N^6 / K`!
  have hGhat0 : Ghat 0 ≈g QGauss.zero := by
    dsimp only [Ghat]
    have h1 : gsum (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * ω.pow (0 * y.val)) ≈g
              gsum (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y))) :=
      gsum_congr (fun y => by rw [Nat.zero_mul]; simp only [QGauss.pow]; exact mul_one_eqv _)
    have h2 : qsum (fun y : Fin N => QRat.ofInt (G y)) ≈q QRat.ofInt (intSum G) := by
      have hgen : ∀ m (f : Fin m → Int), qsum (fun i => QRat.ofInt (f i)) ≈q QRat.ofInt (intSum f) := by
        intro m f; induction m with
        | zero => exact QRat.eqv_refl 0
        | succ m ihm =>
          simp only [qsum, intSum]
          refine QRat.eqv_trans (QRat.eqv_add_congr (ihm (fun i => f i.castSucc)) (QRat.eqv_refl _)) ?_
          unfold QRat.ofInt QRat.eqv; change (intSum _ * 1 + f (Fin.last m) * 1) * 1 = (intSum _ + f (Fin.last m)) * 1; simp
      exact hgen N G
    exact eqv_trans h1 (eqv_trans (gsum_ofQRat _) ⟨QRat.eqv_trans h2 (by rw [hG_sum0]; exact QRat.eqv_refl 0), QRat.eqv_refl 0⟩)
  have hGhatM : (Ghat M).normSq ≤ QRat.mkFrac (4 * (N * N * (N * N) * (N * N))) K hK_pos := by
    have h := hGhat_shift 0
    rw [Nat.zero_add] at h
    have hsub0 : Ghat M - Ghat 0 ≈g Ghat M :=
      eqv_trans (eqv_sub_congr (eqv_refl _) hGhat0)
        ⟨QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by unfold QRat.eqv; decide)) (QRat.add_zero_eqv _),
         QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by unfold QRat.eqv; decide)) (QRat.add_zero_eqv _)⟩
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QGauss.normSq_congr hsub0)) h
  -- (4c) Parseval on `B`: `∑_{r < M} |Bhat r|^2 ≤ 2 * M * b`!
  have hParsevalB : qsum (fun r : Fin M => (Bhat r.val).normSq) ≤ QRat.ofNat (2 * M * b) := by
    -- Expand `|Bhat r|^2 = (Bhat r * (Bhat r).conj).re = ∑_{x, z ∈ B} Re(ω^{r x} (ω^{r z}).conj)`!
    have hpt (r : Fin M) :
        (Bhat r.val).normSq ≈q
        (gsum (fun x : Fin N => gsum (fun z : Fin N =>
          if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero))).re := by
      have h1 : Bhat r.val * (Bhat r.val).conj ≈g
          gsum (fun x : Fin N => gsum (fun z : Fin N =>
            if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)) := by
        dsimp only [Bhat]
        refine eqv_trans (eqv_mul_congr (eqv_refl _) (gsum_conj _)) ?_
        refine eqv_trans (eqv_symm (gsum_mul_right _ _)) ?_
        refine gsum_congr (fun x => ?_)
        refine eqv_trans (eqv_symm (gsum_mul_left _ _)) ?_
        refine gsum_congr (fun z => ?_)
        cases hBx : B x <;> cases hBz : B z
        · exact eqv_trans (zero_mul_eqv _) (eqv_refl _)
        · exact eqv_trans (zero_mul_eqv _) (eqv_refl _)
        · have hz0 : QGauss.zero.conj ≈g QGauss.zero := ⟨QRat.eqv_refl _, by unfold QGauss.zero QRat.eqv; decide⟩
          exact eqv_trans (eqv_mul_congr (eqv_refl _) hz0) (mul_zero_eqv _)
        · exact eqv_refl _
      exact QRat.eqv_trans (QRat.eqv_symm (mul_conj_self_eqv (Bhat r.val)).1) h1.1
    -- Swap `r` inside `(x, z)`!
    have hsum_eqv : qsum (fun r : Fin M => (Bhat r.val).normSq) ≈q
        (gsum (fun x : Fin N => gsum (fun z : Fin N =>
          gsum (fun r : Fin M =>
            if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)))).re := by
      refine QRat.eqv_trans (qsum_congr hpt) ?_
      rw [← gsum_re]
      have hsw1 := gsum_swap (fun (r : Fin M) (x : Fin N) => gsum (fun z : Fin N =>
        if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero))
      have hsw2 : gsum (fun x : Fin N => gsum (fun r : Fin M => gsum (fun z : Fin N =>
          if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero))) ≈g
          gsum (fun x : Fin N => gsum (fun z : Fin N => gsum (fun r : Fin M =>
          if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero))) :=
        gsum_congr (fun x => gsum_swap _)
      exact (eqv_trans hsw1 hsw2).1
    -- Bound each `(x, z)` inner `r`-sum's real part:
    --   * If `x = z` and `B x`: equals `M`!
    --   * If `x ≠ z` and `B x ∧ B z`: `|sum|^2 ≤ 4 M^4 / K ≤ (1 / M^2)^2`, so `Re ≤ 1 / M^2`!
    --   * Otherwise: `0`!
    have hxz_re (x z : Fin N) :
        (gsum (fun r : Fin M =>
          if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)).re ≤
        if B x = true ∧ x = z then QRat.ofNat M else QRat.mkFrac 1 M2 hM2_pos := by
      by_cases hBxz : B x = true ∧ B z = true
      · by_cases heq : x = z
        · subst heq
          simp only [hBxz.1, and_self, ↓reduceIte]
          have h1 : gsum (fun r : Fin M => ω.pow (r.val * x.val) * (ω.pow (r.val * x.val)).conj) ≈g
              gsum (fun _ : Fin M => QGauss.one) :=
            gsum_congr (fun r => qg_mul_conj_one (pow_normSq_one hω_norm _))
          have h2 : (gsum (fun _ : Fin M => QGauss.one)).re ≈q QRat.ofNat M := by
            rw [gsum_re]; exact QRat.eqv_trans (qsum_const 1) (QRat.mul_one_eqv _)
          exact QRat.le_of_eqv (QRat.eqv_trans h1.1 h2)
        · have hcond : ¬ (B x = true ∧ x = z) := fun h => heq h.2
          simp only [hcond, ↓reduceIte]
          -- Let `d = |x - z| ∈ [1, N) ⊂ [1, M)`.
          -- Show `ω^{r x} * (ω^{r z}).conj ≈g ω^{d r}` (if `z ≤ x`) or `(ω^{d r}).conj` (if `x < z`)!
          have hunit_cancel := qg_unit_cancel
          have hns : (gsum (fun r : Fin M =>
              if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)).normSq ≤
              QRat.mkFrac 1 M2 hM2_pos * QRat.mkFrac 1 M2 hM2_pos := by
            have hbound_d : ∀ d, 1 ≤ d → d < M →
                (gsum (fun r : Fin M => ω.pow (d * r.val))).normSq ≤
                QRat.mkFrac 1 M2 hM2_pos * QRat.mkFrac 1 M2 hM2_pos := by
              intro d hd1 hdM
              have h1 := root_geom_sum_bound hm2 hK_pos hK_ge_M2 hω_norm hω_half d hd1 hdM
              have h2 : QRat.mkFrac (4 * (M * M * (M * M))) K hK_pos ≤
                        QRat.mkFrac 1 M2 hM2_pos * QRat.mkFrac 1 M2 hM2_pos := by
                change ((4 * (M * M * (M * M)) : Nat) : Int) * ((M2 * M2 : Nat) : Int) ≤
                       (1 * 1) * (K : Int)
                have hnat : 4 * (M * M * (M * M)) * (M2 * M2) ≤ K := by
                  dsimp only [K, M12, M8, M4, M2]
                  have hle4 : 4 ≤ 1024 * (M * M * (M * M) * (M * M)) := by
                    have : 1 ≤ M * M * (M * M) * (M * M) :=
                      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMpos hMpos) (Nat.mul_pos hMpos hMpos))
                        (Nat.mul_pos hMpos hMpos)
                    omega
                  calc 4 * (M * M * (M * M)) * (M * M * (M * M))
                      = 4 * (M * M * (M * M) * (M * M * (M * M))) := by ac_rfl
                    _ ≤ (1024 * (M * M * (M * M) * (M * M))) * (M * M * (M * M) * (M * M * (M * M))) :=
                        Nat.mul_le_mul_right _ hle4
                    _ = 1024 * (M * M * (M * M) * (M * M * (M * M)) * (M * M * (M * M))) * (M * M) := by ac_rfl
                simp only [Int.one_mul]; exact_mod_cast hnat
              exact QRat.le_trans h1 h2
            by_cases hzx : z.val ≤ x.val
            · let d := x.val - z.val
              have hd1 : 1 ≤ d := by
                have : x.val ≠ z.val := fun h => heq (Fin.ext h); dsimp only [d]; omega
              have hdM : d < M := by have := x.isLt; dsimp only [d]; omega
              have hcongr : gsum (fun r : Fin M =>
                  if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero) ≈g
                  gsum (fun r : Fin M => ω.pow (d * r.val)) :=
                gsum_congr (fun r => by
                  simp only [hBxz.1, hBxz.2, and_self, ↓reduceIte]
                  have hadd : r.val * x.val = d * r.val + r.val * z.val := by
                    dsimp only [d]; rw [Nat.mul_comm d r.val, ← Nat.mul_add]; congr 1; omega
                  rw [hadd]
                  exact eqv_trans (eqv_mul_congr (pow_add_eqv ω (d * r.val) (r.val * z.val)) (eqv_refl _))
                    (hunit_cancel _ _ (pow_normSq_one hω_norm _)))
              exact QRat.le_of_eqv_left (QGauss.normSq_congr hcongr) (hbound_d d hd1 hdM)
            · let d := z.val - x.val
              have hd1 : 1 ≤ d := by dsimp only [d]; omega
              have hdM : d < M := by have := z.isLt; dsimp only [d]; omega
              have hcongr : gsum (fun r : Fin M =>
                  if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero) ≈g
                  (gsum (fun r : Fin M => ω.pow (d * r.val))).conj := by
                refine eqv_trans ?_ (eqv_symm (gsum_conj _))
                refine gsum_congr (fun r => ?_)
                simp only [hBxz.1, hBxz.2, and_self, ↓reduceIte]
                have hadd : r.val * z.val = d * r.val + r.val * x.val := by
                  dsimp only [d]; rw [Nat.mul_comm d r.val, ← Nat.mul_add]; congr 1; omega
                rw [hadd]
                refine eqv_trans (eqv_mul_congr (eqv_refl _)
                  (eqv_trans (eqv_conj_congr (pow_add_eqv ω (d * r.val) (r.val * x.val))) (conj_mul_eqv _ _))) ?_
                refine eqv_trans (mul_comm_eqv _ _) ?_
                refine eqv_trans (mul_assoc_eqv _ _ _) ?_
                refine eqv_trans (eqv_mul_congr (eqv_refl _)
                  (eqv_trans (mul_comm_eqv _ _) (qg_mul_conj_one (pow_normSq_one hω_norm _)))) ?_
                exact mul_one_eqv _
              exact QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_congr hcongr) (QGauss.normSq_conj _))
                (hbound_d d hd1 hdM)
          have habs := re_abs_le_of_normSq_le (by change (0 : Int) * (M2 : Int) ≤ 1 * 1; omega) hns
          exact QRat.le_trans (QRat.le_abs_self _) habs
      · have hcond : ¬ (B x = true ∧ x = z) := fun h => hBxz ⟨h.1, h.2 ▸ h.1⟩
        simp only [hcond, ↓reduceIte]
        have h0 : (gsum (fun r : Fin M =>
            if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)).re ≈q 0 := by
          rw [gsum_re]
          exact QRat.eqv_trans (qsum_congr (fun _ => by simp only [hBxz, ↓reduceIte]; exact QRat.eqv_refl 0)) qsum_zero
        exact QRat.le_of_eqv_left h0 (by change (0 : Int) * (M2 : Int) ≤ 1 * 1; omega)
    -- Sum `hxz_re` over `x, z : Fin N`!
    have hsum_le : (gsum (fun x : Fin N => gsum (fun z : Fin N =>
        gsum (fun r : Fin M =>
          if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)))).re ≤
        QRat.ofNat (M * b) + QRat.ofNat (N * N) * QRat.mkFrac 1 M2 hM2_pos := by
      have hre_nest : (gsum (fun x : Fin N => gsum (fun z : Fin N =>
          gsum (fun r : Fin M =>
            if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)))).re ≈q
          qsum (fun x : Fin N => qsum (fun z : Fin N =>
            (gsum (fun r : Fin M =>
              if B x = true ∧ B z = true then ω.pow (r.val * x.val) * (ω.pow (r.val * z.val)).conj else QGauss.zero)).re)) := by
        rw [gsum_re]
        exact qsum_congr (fun x => by rw [gsum_re]; exact QRat.eqv_refl _)
      have h1 := qsum_le_qsum (fun x => qsum_le_qsum (fun z => hxz_re x z))
      have h2 : qsum (fun x : Fin N => qsum (fun z : Fin N =>
          if B x = true ∧ x = z then QRat.ofNat M else QRat.mkFrac 1 M2 hM2_pos)) ≤
          qsum (fun x : Fin N => qsum (fun z : Fin N =>
            (if B x = true ∧ x = z then QRat.ofNat M else 0) + QRat.mkFrac 1 M2 hM2_pos)) :=
        qsum_le_qsum (fun x => qsum_le_qsum (fun z => by
          split
          · exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
              (QRat.add_le_add (QRat.le_refl _) (by change (0 : Int) * (M2 : Int) ≤ 1 * 1; omega))
          · exact QRat.le_of_eqv (QRat.eqv_symm (QRat.zero_add_eqv _))))
      have hdiag_q : qsum (fun x : Fin N => qsum (fun z : Fin N =>
          if B x = true ∧ x = z then QRat.ofNat M else 0)) ≈q QRat.ofNat (M * b) := by
        have hsing : ∀ (n : Nat) (k : Fin n) (c : QRat),
            qsum (fun i : Fin n => if k = i then c else 0) ≈q c := by
          intro n k c
          have hc := qsum_congr (fun i : Fin n => by
            show (if k = i then c else 0) ≈q c * QRat.ofNat (if i = k then 1 else 0)
            by_cases h : i = k
            · subst h; simp only [↓reduceIte]; exact QRat.eqv_symm (QRat.mul_one_eqv c)
            · have h' : k ≠ i := fun he => h he.symm
              simp only [h, h', ↓reduceIte]; exact QRat.eqv_symm (QRat.mul_zero_eqv c))
          have hofn : ∀ (m : Nat) (g : Fin m → Nat), qsum (fun i => QRat.ofNat (g i)) ≈q QRat.ofNat (natSum g) := by
            intro m g; induction m with
            | zero => exact QRat.eqv_refl 0
            | succ m ihm =>
              simp only [qsum, natSum]
              exact QRat.eqv_trans (QRat.eqv_add_congr (ihm (fun i => g i.castSucc)) (QRat.eqv_refl _))
                (QRat.eqv_symm (QRat.ofNat_add_eqv _ _))
          refine QRat.eqv_trans hc (QRat.eqv_trans (qsum_mul_left c _) ?_)
          exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl c)
            (QRat.eqv_trans (hofn n _) (by rw [natSum_indicator_single k]; exact QRat.eqv_refl 1)))
            (QRat.mul_one_eqv c)
        have hin (x : Fin N) :
            qsum (fun z : Fin N => if B x = true ∧ x = z then QRat.ofNat M else 0) ≈q
            QRat.ofNat M * QRat.ofNat (if B x then 1 else 0) := by
          cases hBx : B x with
          | false =>
            simp only [Bool.false_eq_true, false_and, ↓reduceIte]
            exact QRat.eqv_trans qsum_zero (QRat.eqv_symm (QRat.mul_zero_eqv _))
          | true =>
            simp only [true_and, ↓reduceIte]
            exact QRat.eqv_trans (hsing N x (QRat.ofNat M)) (QRat.eqv_symm (QRat.mul_one_eqv _))
        have hofn : ∀ (m : Nat) (g : Fin m → Nat), qsum (fun i => QRat.ofNat (g i)) ≈q QRat.ofNat (natSum g) := by
          intro m g; induction m with
          | zero => exact QRat.eqv_refl 0
          | succ m ihm =>
            simp only [qsum, natSum]
            exact QRat.eqv_trans (QRat.eqv_add_congr (ihm (fun i => g i.castSucc)) (QRat.eqv_refl _))
              (QRat.eqv_symm (QRat.ofNat_add_eqv _ _))
        refine QRat.eqv_trans (qsum_congr hin) (QRat.eqv_trans (qsum_mul_left (QRat.ofNat M) _) ?_)
        exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (hofn N _))
          (QRat.eqv_symm (QRat.ofNat_mul_eqv M b))
      have herr_q : qsum (fun _ : Fin N => qsum (fun _ : Fin N => QRat.mkFrac 1 M2 hM2_pos)) ≈q
                    QRat.ofNat (N * N) * QRat.mkFrac 1 M2 hM2_pos := by
        refine QRat.eqv_trans (qsum_congr (fun _ => qsum_const _)) ?_
        refine QRat.eqv_trans (qsum_const _) ?_
        exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv N N)) (QRat.eqv_refl _))
      have hsplit2 := QRat.eqv_trans (qsum_congr (fun x => qsum_add _ _))
        (QRat.eqv_trans (qsum_add _ _) (QRat.eqv_add_congr hdiag_q herr_q))
      exact QRat.le_of_eqv_left hre_nest (QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_of_eqv hsplit2)))
    -- Since `N^2 / M^2 ≤ 1 ≤ M * b`, `M * b + N^2 / M^2 ≤ 2 * M * b`!
    have htail : QRat.ofNat (N * N) * QRat.mkFrac 1 M2 hM2_pos ≤ QRat.ofNat (M * b) := by
      change (((N * N : Nat) : Int) * 1) * 1 ≤ ((M * b : Nat) : Int) * ((1 * M2 : Nat) : Int)
      have hnat : N * N ≤ (M * b) * M2 := by
        have hNM : N ≤ M := by omega
        calc N * N ≤ M * M := Nat.mul_le_mul hNM hNM
          _ ≤ (M * b) * (M * M) := by
            have h1 : 1 ≤ M * b := Nat.mul_pos hMpos hb_pos
            have := Nat.mul_le_mul_right (M * M) h1; simpa using this
      simp only [Int.mul_one, Nat.one_mul]; exact_mod_cast hnat
    have h2Mb : QRat.ofNat (M * b) + QRat.ofNat (M * b) ≈q QRat.ofNat (2 * M * b) := by
      have : 2 * M * b = M * b + M * b := by grind
      rw [this]; exact QRat.eqv_symm (QRat.ofNat_add_eqv _ _)
    exact QRat.le_of_eqv_left hsum_eqv
      (QRat.le_trans hsum_le (QRat.le_trans (QRat.add_le_add (QRat.le_refl _) htail) (QRat.le_of_eqv h2Mb)))
  -- Step 5: Exact Fourier Extraction — there exists `1 ≤ r' < M` with `1024 * |Ghat r'|^2 ≥ a^4`!
  have hex_freq : ∃ r' : Nat, 1 ≤ r' ∧ r' < M ∧
      QRat.ofNat (a * a * (a * a)) ≤ QRat.ofNat 1024 * (Ghat r').normSq := by
    apply Classical.byContradiction
    intro hno
    have hsmall_all : ∀ r' : Nat, 1 ≤ r' → r' < M →
        QRat.ofNat 1024 * (Ghat r').normSq ≤ QRat.ofNat (a * a * (a * a)) := by
      intro r' h1 h2
      rcases QRat.le_total (QRat.ofNat 1024 * (Ghat r').normSq) (QRat.ofNat (a * a * (a * a))) with hle | hge
      · exact hle
      · exact absurd ⟨r', h1, h2, hge⟩ hno
    let S : QGauss := gsum (fun r : Fin M => (Bhat r.val * Bhat r.val) * (Ghat (2 * r.val)).conj)
    have hS_approx : (S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq ≤
        QRat.mkFrac (4 * (N * N * (N * N) * (N * N * (N * N))) * M4) K hK_pos := by
      have hS_exp : S ≈g gsum (fun x : Fin N => gsum (fun z : Fin N => gsum (fun y : Fin N =>
          if B x = true ∧ B z = true then
            QGauss.ofQRat (QRat.ofInt (G y)) *
              gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj)
          else QGauss.zero))) := by
        have hterm_r (r : Fin M) :
            (Bhat r.val * Bhat r.val) * (Ghat (2 * r.val)).conj ≈g
            gsum (fun x : Fin N => gsum (fun z : Fin N => gsum (fun y : Fin N =>
              if B x = true ∧ B z = true then
                QGauss.ofQRat (QRat.ofInt (G y)) *
                  ((ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj)
              else QGauss.zero))) := by
          dsimp only [Bhat, Ghat]
          have hGconj : (gsum (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * ω.pow (2 * r.val * y.val))).conj ≈g
              gsum (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * (ω.pow (2 * r.val * y.val)).conj) := by
            refine eqv_trans (gsum_conj _) (gsum_congr (fun y => ?_))
            refine eqv_trans (conj_mul_eqv _ _) (eqv_mul_congr (qg_ofQRat_conj _) (eqv_refl _))
          have hBB : gsum (fun x : Fin N => if B x then ω.pow (r.val * x.val) else QGauss.zero) *
                     gsum (fun z : Fin N => if B z then ω.pow (r.val * z.val) else QGauss.zero) ≈g
                     gsum (fun x : Fin N => gsum (fun z : Fin N =>
                       if B x = true ∧ B z = true then ω.pow (r.val * x.val) * ω.pow (r.val * z.val) else QGauss.zero)) := by
            refine eqv_trans (eqv_symm (gsum_mul_right _ _)) (gsum_congr (fun x => ?_))
            refine eqv_trans (eqv_symm (gsum_mul_left _ _)) (gsum_congr (fun z => ?_))
            cases B x <;> cases B z
            · exact zero_mul_eqv _
            · exact zero_mul_eqv _
            · exact mul_zero_eqv _
            · exact eqv_refl _
          refine eqv_trans (eqv_mul_congr hBB hGconj) ?_
          refine eqv_trans (eqv_symm (gsum_mul_right _ _)) (gsum_congr (fun x => ?_))
          refine eqv_trans (eqv_symm (gsum_mul_right _ _)) (gsum_congr (fun z => ?_))
          refine eqv_trans (eqv_symm (gsum_mul_left _ _)) (gsum_congr (fun y => ?_))
          by_cases hxz : B x = true ∧ B z = true
          · simp only [hxz]
            refine eqv_trans (mul_comm_eqv _ _) ?_
            refine eqv_trans (mul_assoc_eqv _ _ _) ?_
            exact eqv_mul_congr (eqv_refl _) (mul_comm_eqv _ _)
          · simp only [hxz, ↓reduceIte]; exact zero_mul_eqv _
        refine eqv_trans (gsum_congr hterm_r) ?_
        refine eqv_trans (gsum_swap _) (gsum_congr (fun x => ?_))
        refine eqv_trans (gsum_swap _) (gsum_congr (fun z => ?_))
        refine eqv_trans (gsum_swap _) (gsum_congr (fun y => ?_))
        by_cases hxz : B x = true ∧ B z = true
        · simp only [hxz]; exact gsum_mul_left _ _
        · simp only [hxz, ↓reduceIte]; exact gsum_zero_eqv M
      have hMT_exp : QGauss.ofQRat (QRat.ofInt ((M : Int) * T)) ≈g
          gsum (fun x : Fin N => gsum (fun z : Fin N => gsum (fun y : Fin N =>
            if B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val then
              QGauss.ofQRat (QRat.ofInt ((M : Int) * G y))
            else QGauss.zero))) := by
        have hofI : ∀ (n : Nat) (f : Fin n → Int),
            gsum (fun i => QGauss.ofQRat (QRat.ofInt (f i))) ≈g QGauss.ofQRat (QRat.ofInt (intSum f)) := by
          intro n f; induction n with
          | zero => exact eqv_refl _
          | succ n ihn =>
            simp only [gsum, intSum]
            exact eqv_trans (eqv_add_congr (ihn (fun i => f i.castSucc)) (eqv_refl _)) (qg_ofInt_add _ _)
        have hmul_T : (M : Int) * T = intSum (fun x : Fin N => intSum (fun z : Fin N => intSum (fun y : Fin N =>
            if B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val then (M : Int) * G y else 0))) := by
          dsimp only [T]
          rw [← intSum_mul_left]
          refine intSum_congr (fun x => ?_)
          rw [← intSum_mul_left]
          refine intSum_congr (fun z => ?_)
          rw [← intSum_mul_left]
          exact intSum_congr (fun y => by split <;> simp)
        rw [hmul_T]
        refine eqv_symm (eqv_trans (gsum_congr (fun x => eqv_trans (gsum_congr (fun z => eqv_trans
          (gsum_congr (fun y => by split <;> exact eqv_refl _))
          (hofI N _))) (hofI N _))) (hofI N _))
      let errTerm (x z y : Fin N) : QGauss :=
        (if B x = true ∧ B z = true then
          QGauss.ofQRat (QRat.ofInt (G y)) *
            gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj)
        else QGauss.zero) -
        (if B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val then
          QGauss.ofQRat (QRat.ofInt ((M : Int) * G y))
        else QGauss.zero)
      have hdiff_eq : S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T)) ≈g
          gsum (fun x : Fin N => gsum (fun z : Fin N => gsum (fun y : Fin N => errTerm x z y))) := by
        refine eqv_trans (eqv_sub_congr hS_exp hMT_exp) ?_
        refine eqv_trans (eqv_symm (gsum_sub _ _)) (gsum_congr (fun x => ?_))
        refine eqv_trans (eqv_symm (gsum_sub _ _)) (gsum_congr (fun z => ?_))
        exact eqv_symm (gsum_sub _ _)
      have herr_pt (x z y : Fin N) :
          (errTerm x z y).normSq ≤ QRat.mkFrac (4 * (N * N) * M4) K hK_pos := by
        dsimp only [errTerm]
        by_cases hxz : B x = true ∧ B z = true
        · by_cases hap : x.val + z.val = 2 * y.val
          · have hcond : B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val := ⟨hxz.1, hxz.2, hap⟩
            simp only [hxz, hcond]
            have hr1 (r : Fin M) :
                (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj ≈g QGauss.one := by
              have hadd : r.val * x.val + r.val * z.val = 2 * r.val * y.val := by
                rw [← Nat.mul_add, hap]; ac_rfl
              refine eqv_trans (eqv_mul_congr (eqv_symm (pow_add_eqv ω _ _)) (eqv_refl _)) ?_
              rw [hadd]
              exact eqv_trans (mul_conj_self_eqv _) ⟨pow_normSq_one hω_norm _, QRat.eqv_refl 0⟩
            have hsumM : gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj) ≈g
                         QGauss.ofQRat (QRat.ofNat M) := by
              refine eqv_trans (gsum_congr hr1) ?_
              constructor
              · rw [gsum_re]; exact QRat.eqv_trans (qsum_const 1) (QRat.mul_one_eqv _)
              · rw [gsum_im]; exact qsum_zero
            have hprodM : QGauss.ofQRat (QRat.ofInt (G y)) * QGauss.ofQRat (QRat.ofNat M) ≈g
                          QGauss.ofQRat (QRat.ofInt ((M : Int) * G y)) :=
              qg_ofInt_mul_ofNat (G y) M
            have hz0 : QGauss.ofQRat (QRat.ofInt (G y)) *
                gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj) -
                QGauss.ofQRat (QRat.ofInt ((M : Int) * G y)) ≈g QGauss.zero :=
              eqv_trans (eqv_sub_congr (eqv_trans (eqv_mul_congr (eqv_refl _) hsumM) hprodM) (eqv_refl _))
                (sub_self_eqv _)
            exact QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_congr hz0) qg_zero_normSq)
              (qrat_mkFrac_nonneg _ K hK_pos (Int.natCast_nonneg _))
          · have hcond : ¬ (B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val) := fun h => hap h.2.2
            simp only [hxz, hap, and_false, ↓reduceIte]
            have hsub0 (u : QGauss) : u - QGauss.zero ≈g u :=
              ⟨QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by unfold QRat.eqv; decide)) (QRat.add_zero_eqv _),
               QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by unfold QRat.eqv; decide)) (QRat.add_zero_eqv _)⟩
            have hunit_cancel := qg_unit_cancel
            have hgeom : (gsum (fun r : Fin M =>
                (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj)).normSq ≤
                QRat.mkFrac (4 * M4) K hK_pos := by
              by_cases hle : 2 * y.val ≤ x.val + z.val
              · let d := x.val + z.val - 2 * y.val
                have hd1 : 1 ≤ d := by dsimp only [d]; omega
                have hdM : d < M := by have := x.isLt; have := z.isLt; dsimp only [d]; omega
                have hc : gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj) ≈g
                          gsum (fun r : Fin M => ω.pow (d * r.val)) :=
                  gsum_congr (fun r => by
                    have he : r.val * x.val + r.val * z.val = d * r.val + 2 * r.val * y.val := by
                      dsimp only [d]; have : r.val * (x.val + z.val) = r.val * d + r.val * (2 * y.val) := by
                        rw [← Nat.mul_add]; congr 1; omega
                      rw [Nat.mul_add] at this; grind
                    refine eqv_trans (eqv_mul_congr (eqv_symm (pow_add_eqv ω _ _)) (eqv_refl _)) ?_
                    rw [he]
                    exact eqv_trans (eqv_mul_congr (pow_add_eqv ω _ _) (eqv_refl _))
                      (hunit_cancel _ _ (pow_normSq_one hω_norm _)))
                exact QRat.le_of_eqv_left (QGauss.normSq_congr hc)
                  (root_geom_sum_bound hm2 hK_pos hK_ge_M2 hω_norm hω_half d hd1 hdM)
              · let d := 2 * y.val - (x.val + z.val)
                have hd1 : 1 ≤ d := by dsimp only [d]; omega
                have hdM : d < M := by have := y.isLt; dsimp only [d]; omega
                have hc : gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj) ≈g
                          (gsum (fun r : Fin M => ω.pow (d * r.val))).conj := by
                  refine eqv_trans ?_ (eqv_symm (gsum_conj _))
                  refine gsum_congr (fun r => ?_)
                  have he : 2 * r.val * y.val = d * r.val + (r.val * x.val + r.val * z.val) := by
                    dsimp only [d]; have : r.val * (2 * y.val) = r.val * d + r.val * (x.val + z.val) := by
                      rw [← Nat.mul_add]; congr 1; omega
                    rw [Nat.mul_add] at this; grind
                  refine eqv_trans (eqv_mul_congr (eqv_symm (pow_add_eqv ω _ _)) (eqv_refl _)) ?_
                  rw [he]
                  refine eqv_trans (eqv_mul_congr (eqv_refl _)
                    (eqv_trans (eqv_conj_congr (pow_add_eqv ω _ _)) (conj_mul_eqv _ _))) ?_
                  refine eqv_trans (mul_comm_eqv _ _) (eqv_trans (mul_assoc_eqv _ _ _) ?_)
                  refine eqv_trans (eqv_mul_congr (eqv_refl _)
                    (eqv_trans (mul_comm_eqv _ _) (qg_mul_conj_one (pow_normSq_one hω_norm _)))) ?_
                  exact mul_one_eqv _
                exact QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_congr hc) (QGauss.normSq_conj _))
                  (root_geom_sum_bound hm2 hK_pos hK_ge_M2 hω_norm hω_half d hd1 hdM)
            have hGn : (QGauss.ofQRat (QRat.ofInt (G y))).normSq ≤ QRat.ofNat (N * N) :=
              qg_ofInt_normSq_le (G y) N (hG_abs y)
            have hmul : (QGauss.ofQRat (QRat.ofInt (G y)) *
                gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj) -
                QGauss.zero).normSq ≈q
                (QGauss.ofQRat (QRat.ofInt (G y))).normSq *
                (gsum (fun r : Fin M => (ω.pow (r.val * x.val) * ω.pow (r.val * z.val)) * (ω.pow (2 * r.val * y.val)).conj)).normSq :=
              QRat.eqv_trans (QGauss.normSq_congr (hsub0 _)) (QGauss.normSq_mul _ _)
            have hcomb := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hgeom)
              (QRat.mul_le_mul_of_nonneg_right (qrat_mkFrac_nonneg (4 * M4) K hK_pos (by omega)) hGn)
            have heq : QRat.ofNat (N * N) * QRat.mkFrac (4 * M4) K hK_pos ≈q
                       QRat.mkFrac (4 * (N * N) * M4) K hK_pos := by
              unfold QRat.mkFrac QRat.eqv
              change (((N * N : Nat) : Int) * ((4 * M4 : Nat) : Int)) * (K : Int) =
                     ((4 * (N * N) * M4 : Nat) : Int) * ((1 * K : Nat) : Int)
              simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
            exact QRat.le_of_eqv_left hmul (QRat.le_trans hcomb (QRat.le_of_eqv heq))
        · have hcond : ¬ (B x = true ∧ B z = true ∧ x.val + z.val = 2 * y.val) := fun h => hxz ⟨h.1, h.2.1⟩
          simp only [hxz, hcond, ↓reduceIte]
          have hz0 : (QGauss.zero - QGauss.zero).normSq ≈q 0 := by
            unfold QGauss.zero QGauss.normSq QRat.eqv; decide
          exact QRat.le_of_eqv_left hz0
            (by change (0 : Int) * (K : Int) ≤ ((4 * (N * N) * M4 : Nat) : Int) * 1; omega)
      have h3x : (gsum (fun x : Fin N => gsum (fun z : Fin N => gsum (fun y : Fin N => errTerm x z y)))).normSq ≤
          QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N *
            QRat.mkFrac (4 * (N * N) * M4) K hK_pos))))) := by
        have hstep1 := QGauss.normSq_gsum_le (fun x : Fin N => gsum (fun z : Fin N => gsum (fun y : Fin N => errTerm x z y)))
        have hstep2 (x : Fin N) : (gsum (fun z : Fin N => gsum (fun y : Fin N => errTerm x z y))).normSq ≤
            QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * QRat.mkFrac (4 * (N * N) * M4) K hK_pos))) := by
          have hs2 := QGauss.normSq_gsum_le (fun z : Fin N => gsum (fun y : Fin N => errTerm x z y))
          have hs3 (z : Fin N) : (gsum (fun y : Fin N => errTerm x z y)).normSq ≤
              QRat.ofNat N * (QRat.ofNat N * QRat.mkFrac (4 * (N * N) * M4) K hK_pos) := by
            have h1 := QGauss.normSq_gsum_le (fun y : Fin N => errTerm x z y)
            have h2 := QRat.le_trans (qsum_le_qsum (fun y => herr_pt x z y)) (QRat.le_of_eqv (qsum_const _))
            exact QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) h2)
          have h2 := QRat.le_trans (qsum_le_qsum hs3) (QRat.le_of_eqv (qsum_const _))
          exact QRat.le_trans hs2 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) h2)
        have h2 := QRat.le_trans (qsum_le_qsum hstep2) (QRat.le_of_eqv (qsum_const _))
        exact QRat.le_trans hstep1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) h2)
      have hfin : QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat N *
          QRat.mkFrac (4 * (N * N) * M4) K hK_pos))))) ≈q
          QRat.mkFrac (4 * (N * N * (N * N) * (N * N * (N * N))) * M4) K hK_pos := by
        unfold QRat.mkFrac QRat.eqv
        change ((N : Int) * ((N : Int) * ((N : Int) * ((N : Int) * ((N : Int) * ((N : Int) * ((4 * (N * N) * M4 : Nat) : Int))))))) * (K : Int) =
               ((4 * (N * N * (N * N) * (N * N * (N * N))) * M4 : Nat) : Int) * ((1 * (1 * (1 * (1 * (1 * (1 * K))))) : Nat) : Int)
        simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
      exact QRat.le_of_eqv_left (QGauss.normSq_congr hdiff_eq) (QRat.le_trans h3x (QRat.le_of_eqv hfin))
    have hS_lower : QRat.ofNat (M * M * (a * a) * (b * b * (b * b))) ≤ QRat.ofNat 16 * S.normSq := by
      have hMT_sq : QRat.ofNat (M * M * (a * a) * (b * b * (b * b))) ≤
                    QRat.ofNat 4 * (QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq := by
        have h1 : (M : Int) * ((a : Int) * ((b : Int) * (b : Int))) ≤ 2 * ((M : Int) * (-T)) := by
          have := Int.mul_le_mul_of_nonneg_left hnegT_ge (by omega : (0 : Int) ≤ (M : Int))
          have hrew : (M : Int) * (2 * -T) = 2 * ((M : Int) * -T) := by ac_rfl
          rw [hrew] at this; exact this
        have hnn : (0 : Int) ≤ (M : Int) * ((a : Int) * ((b : Int) * (b : Int))) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
        have hsq := Int.mul_le_mul h1 h1 hnn (Int.le_trans hnn h1)
        have hL : (M : Int) * ((a : Int) * ((b : Int) * (b : Int))) *
                  ((M : Int) * ((a : Int) * ((b : Int) * (b : Int)))) =
                  ((M * M * (a * a) * (b * b * (b * b)) : Nat) : Int) := by
          simp only [Int.natCast_mul]; ac_rfl
        have hR : 2 * ((M : Int) * -T) * (2 * ((M : Int) * -T)) =
                  4 * ((M : Int) * T * ((M : Int) * T)) := by
          rw [Int.mul_neg]; grind
        rw [hL, hR] at hsq
        change ((M * M * (a * a) * (b * b * (b * b)) : Nat) : Int) * 1 ≤
               (4 * (((M : Int) * T) * ((M : Int) * T) * 1 + 0 * 0 * 1)) * 1
        simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; exact hsq
      have hpar : (QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq ≤
                  QRat.ofNat 2 * S.normSq + QRat.ofNat 2 * (S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq := by
        have hsp : QGauss.ofQRat (QRat.ofInt ((M : Int) * T)) ≈g
                   S - (S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T))) := by
          have qs (x y : QRat) : x - (x - y) ≈q y := by
            have hna : -(x - y) ≈q -x + y := by
              unfold QRat.eqv
              change (-(x.num * (y.den : Int) + (-y.num) * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
                     ((-x.num) * (y.den : Int) + y.num * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
              congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
            refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl x) hna) ?_
            refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv x (-x) y)) ?_
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_neg_eqv x) (QRat.eqv_refl y)) (QRat.zero_add_eqv y)
          exact eqv_symm ⟨qs _ _, qs _ _⟩
        exact QRat.le_of_eqv_left (QGauss.normSq_congr hsp) (normSq_sub_le S _)
      have herr_tiny : QRat.ofNat 8 * (S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq ≤ (1 : QRat) := by
        have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 8) hS_approx
        have h2 : QRat.ofNat 8 * QRat.mkFrac (4 * (N * N * (N * N) * (N * N * (N * N))) * M4) K hK_pos ≤ (1 : QRat) := by
          change (8 * ((4 * (N * N * (N * N) * (N * N * (N * N))) * M4 : Nat) : Int)) * 1 ≤ 1 * ((1 * K : Nat) : Int)
          have hNM : N ≤ M := by omega
          have hN8_M8 : N * N * (N * N) * (N * N * (N * N)) ≤ M8 := by
            have hN2 : N * N ≤ M2 := Nat.mul_le_mul hNM hNM
            have hN4 : N * N * (N * N) ≤ M4 := Nat.mul_le_mul hN2 hN2
            exact Nat.mul_le_mul hN4 hN4
          have hnat : 8 * (4 * (N * N * (N * N) * (N * N * (N * N))) * M4) ≤ K := by
            dsimp only [K, M12]
            calc 8 * (4 * (N * N * (N * N) * (N * N * (N * N))) * M4)
                ≤ 8 * (4 * M8 * M4) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right M4 (Nat.mul_le_mul_left 4 hN8_M8))
              _ = 32 * (M8 * M4) := by ac_rfl
              _ ≤ 1024 * (M8 * M4) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ 1024 * (M8 * M4) * M2 := Nat.le_mul_of_pos_right _ hM2_pos
          simp only [Int.mul_one, Int.one_mul, Nat.one_mul]; exact_mod_cast hnat
        exact QRat.le_trans h1 h2
      have h1_le_half : 2 ≤ M * M * (a * a) * (b * b * (b * b)) := by
        have hM2 : 2 ≤ M * M := by
          have : 2 ≤ M := by omega
          have := Nat.mul_le_mul this this; omega
        have hpos : 1 ≤ a * a * (b * b * (b * b)) :=
          Nat.mul_pos (Nat.mul_pos ha_pos ha_pos) (Nat.mul_pos (Nat.mul_pos hb_pos hb_pos) (Nat.mul_pos hb_pos hb_pos))
        have h3 := Nat.mul_le_mul hM2 hpos
        rw [Nat.mul_one, ← Nat.mul_assoc] at h3; exact h3
      have h8S : QRat.ofNat (M * M * (a * a) * (b * b * (b * b))) ≤ QRat.ofNat 8 * S.normSq + 1 := by
        have h4par := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) hpar
        have hdist : QRat.ofNat 4 * (QRat.ofNat 2 * S.normSq + QRat.ofNat 2 * (S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq) ≈q
                     QRat.ofNat 8 * S.normSq + QRat.ofNat 8 * (S - QGauss.ofQRat (QRat.ofInt ((M : Int) * T))).normSq := by
          refine QRat.eqv_trans (QRat.mul_add_eqv _ _ _) (QRat.eqv_add_congr ?_ ?_)
          · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
              (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 4 2)) (QRat.eqv_refl _))
          · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
              (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 4 2)) (QRat.eqv_refl _))
        exact QRat.le_trans hMT_sq (QRat.le_trans h4par
          (QRat.le_trans (QRat.le_of_eqv hdist) (QRat.add_le_add (QRat.le_refl _) herr_tiny)))
      exact qrat_x_le_8y_plus_1 _ _ h1_le_half h8S
    -- (5b) Bound `400 * |Ghat (2 * r)|^2 ≤ a^4` for EVERY `r : Fin M`!
    have hGhat_all (r : Fin M) :
        QRat.ofNat 400 * (Ghat (2 * r.val)).normSq ≤ QRat.ofNat (a * a * (a * a)) := by
      have herr_tiny : QRat.ofNat 800 * QRat.mkFrac (4 * (N * N * (N * N) * (N * N))) K hK_pos ≤ (1 : QRat) := by
        change (800 * ((4 * (N * N * (N * N) * (N * N)) : Nat) : Int)) * 1 ≤ 1 * ((1 * K : Nat) : Int)
        have hNM : N ≤ M := by omega
        have hN6 : N * N * (N * N) * (N * N) ≤ M12 := by
          have hN2 : N * N ≤ M2 := Nat.mul_le_mul hNM hNM
          have hN4 : N * N * (N * N) ≤ M4 := Nat.mul_le_mul hN2 hN2
          have hN6' : N * N * (N * N) * (N * N) ≤ M4 * M2 := Nat.mul_le_mul hN4 hN2
          have hM6_le : M4 * M2 ≤ M12 := by
            dsimp only [M12, M8]
            have h1 : M2 ≤ M4 * M4 := by
              have : 1 ≤ M2 * M4 := Nat.mul_pos hM2_pos hM4_pos
              have := Nat.mul_le_mul_left M2 this; dsimp only [M4] at *; grind
            calc M4 * M2 ≤ M4 * (M4 * M4) := Nat.mul_le_mul_left M4 h1
              _ = M4 * M4 * M4 := by ac_rfl
          exact Nat.le_trans hN6' hM6_le
        have hM2_ge4 : 4 ≤ M2 := by
          have : 2 ≤ M := by omega
          have := Nat.mul_le_mul this this; dsimp only [M2]; omega
        have hnat : 800 * (4 * (N * N * (N * N) * (N * N))) ≤ K := by
          dsimp only [K]
          calc 800 * (4 * (N * N * (N * N) * (N * N)))
              = 3200 * (N * N * (N * N) * (N * N)) := by ac_rfl
            _ ≤ 4096 * M12 := Nat.mul_le_mul (by omega) hN6
            _ = 1024 * M12 * 4 := by ac_rfl
            _ ≤ 1024 * M12 * M2 := Nat.mul_le_mul_left _ hM2_ge4
        rw [Int.mul_one, Int.one_mul, Nat.one_mul]
        exact Int.ofNat_le.mpr hnat
      have ha4_ge1 : (1 : QRat) ≤ QRat.ofNat (a * a * (a * a)) :=
        (QRat.ofNat_le_iff _ _).mpr (Nat.mul_pos (Nat.mul_pos ha_pos ha_pos) (Nat.mul_pos ha_pos ha_pos))
      by_cases hr0 : r.val = 0
      · rw [hr0, Nat.mul_zero]
        have h0 : (Ghat 0).normSq ≈q 0 := QRat.eqv_trans (QGauss.normSq_congr hGhat0) qg_zero_normSq
        have hm0 : QRat.ofNat 400 * (Ghat 0).normSq ≈q 0 :=
          QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h0) (QRat.mul_zero_eqv _)
        exact QRat.le_of_eqv_left hm0 (by rw [QRat.zero_le_iff]; exact Int.natCast_nonneg _)
      · by_cases hlt : 2 * r.val < M
        · have hs := hsmall_all (2 * r.val) (by omega) hlt
          have h400 : QRat.ofNat 400 * (Ghat (2 * r.val)).normSq ≤ QRat.ofNat 1024 * (Ghat (2 * r.val)).normSq :=
            QRat.mul_le_mul_of_nonneg_right (QGauss.normSq_nonneg _) ((QRat.ofNat_le_iff _ _).mpr (by omega))
          exact QRat.le_trans h400 hs
        · by_cases heqM : 2 * r.val = M
          · rw [heqM]
            have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 400) hGhatM
            have h2 := QRat.mul_le_mul_of_nonneg_right
              (qrat_mkFrac_nonneg ((4 * (N * N * (N * N) * (N * N)) : Nat) : Int) K hK_pos (Int.natCast_nonneg _))
              ((QRat.ofNat_le_iff 400 800).mpr (by omega))
            exact QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_trans herr_tiny ha4_ge1))
          · let r' := 2 * r.val - M
            have hr'1 : 1 ≤ r' := by dsimp only [r']; omega
            have hr'M : r' < M := by have := r.isLt; dsimp only [r']; omega
            have h2r_eq : 2 * r.val = r' + M := by dsimp only [r']; omega
            rw [h2r_eq]
            have hsplit : Ghat (r' + M) ≈g (Ghat (r' + M) - Ghat r') + Ghat r' := by
              have qs (x y : QRat) : (x - y) + y ≈q x :=
                QRat.eqv_trans (QRat.add_assoc_eqv x (-y) y)
                  (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl x)
                    (QRat.eqv_trans (QRat.add_comm_eqv (-y) y) (QRat.add_neg_eqv y))) (QRat.add_zero_eqv x))
              exact eqv_symm ⟨qs _ _, qs _ _⟩
            have hpar := QRat.le_of_eqv_left (QGauss.normSq_congr hsplit)
              (QGauss.normSq_add_le (Ghat (r' + M) - Ghat r') (Ghat r'))
            have hsh := hGhat_shift r'
            have hsm := hsmall_all r' hr'1 hr'M
            have h400par := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 400) hpar
            have hdist : QRat.ofNat 400 * (QRat.ofNat 2 * (Ghat (r' + M) - Ghat r').normSq + QRat.ofNat 2 * (Ghat r').normSq) ≈q
                         QRat.ofNat 800 * (Ghat (r' + M) - Ghat r').normSq + QRat.ofNat 800 * (Ghat r').normSq := by
              refine QRat.eqv_trans (QRat.mul_add_eqv _ _ _) (QRat.eqv_add_congr ?_ ?_)
              · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
                  (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 400 2)) (QRat.eqv_refl _))
              · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
                  (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 400 2)) (QRat.eqv_refl _))
            have h1st := QRat.le_trans
              (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 800) hsh) herr_tiny
            have htot := QRat.le_trans h400par (QRat.le_trans (QRat.le_of_eqv hdist)
              (QRat.add_le_add h1st (QRat.le_refl _)))
            have ha_ge4 : 4 ≤ a := by
              have h1 : 4 * D ≤ N := by
                have h4_8 : 4 * D ≤ 8192 * D := by omega
                have h8_8D : 8192 * D ≤ 8192 * D * D := Nat.le_mul_of_pos_right _ (by omega)
                have hpos8 : 0 < 8192 * D * D := Nat.mul_pos (by omega) (by omega)
                exact Nat.le_trans (Nat.le_trans h4_8 h8_8D) (Nat.le_trans (Nat.le_mul_of_pos_right _ hpos8) hN_ge)
              have h2 : 4 * D ≤ D * a := Nat.le_trans h1 hdens
              rw [Nat.mul_comm D a] at h2
              exact Nat.le_of_mul_le_mul_right h2 (by omega)
            have ha4_ge256 : 256 ≤ a * a * (a * a) := by
              have h1 : 16 ≤ a * a := Nat.mul_le_mul ha_ge4 ha_ge4
              exact Nat.mul_le_mul h1 h1
            exact QRat.le_trans htot (qrat_1_plus_800g_le_a4 (a * a * (a * a)) _ ha4_ge256 hsm)
    -- (5c) Complex Cauchy–Schwarz contradiction: `400 * b^2 ≤ 64 * a^2 ≤ 256 * b^2`!
    have hcs_S := normSq_gsum_mul_le
      (fun r : Fin M => Bhat r.val)
      (fun r : Fin M => Bhat r.val * (Ghat (2 * r.val)).conj)
    have hS_rew : S ≈g gsum (fun r : Fin M => Bhat r.val * (Bhat r.val * (Ghat (2 * r.val)).conj)) :=
      gsum_congr (fun r => mul_assoc_eqv _ _ _)
    have hV_le : QRat.ofNat 400 * qsum (fun r : Fin M => (Bhat r.val * (Ghat (2 * r.val)).conj).normSq) ≤
                 QRat.ofNat (a * a * (a * a)) * qsum (fun r : Fin M => (Bhat r.val).normSq) := by
      have hterm (r : Fin M) :
          QRat.ofNat 400 * (Bhat r.val * (Ghat (2 * r.val)).conj).normSq ≤
          QRat.ofNat (a * a * (a * a)) * (Bhat r.val).normSq := by
        have hn : (Bhat r.val * (Ghat (2 * r.val)).conj).normSq ≈q
                  (Bhat r.val).normSq * (Ghat (2 * r.val)).normSq :=
          QRat.eqv_trans (QGauss.normSq_mul _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QGauss.normSq_conj _))
        have h1 : QRat.ofNat 400 * ((Bhat r.val).normSq * (Ghat (2 * r.val)).normSq) ≈q
                  (Bhat r.val).normSq * (QRat.ofNat 400 * (Ghat (2 * r.val)).normSq) :=
          QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
            (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _))
              (QRat.mul_assoc_eqv _ _ _))
        exact QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hn) h1)
          (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) (hGhat_all r))
            (QRat.le_of_eqv (QRat.mul_comm_eqv _ _)))
      exact QRat.le_of_eqv_left (QRat.eqv_symm (qsum_mul_left _ _))
        (QRat.le_trans (qsum_le_qsum hterm) (QRat.le_of_eqv (qsum_mul_left _ _)))
    let PB := qsum (fun r : Fin M => (Bhat r.val).normSq)
    have hPB_nn : (0 : QRat) ≤ PB := qsum_nonneg (fun r => QGauss.normSq_nonneg _)
    have h400S_le : QRat.ofNat 400 * S.normSq ≤ QRat.ofNat (a * a * (a * a)) * (QRat.ofNat (2 * M * b) * QRat.ofNat (2 * M * b)) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 400)
        (QRat.le_of_eqv_left (QGauss.normSq_congr hS_rew) hcs_S)
      have h2 : QRat.ofNat 400 * (PB * qsum (fun r : Fin M => (Bhat r.val * (Ghat (2 * r.val)).conj).normSq)) ≈q
                PB * (QRat.ofNat 400 * qsum (fun r : Fin M => (Bhat r.val * (Ghat (2 * r.val)).conj).normSq)) :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _))
            (QRat.mul_assoc_eqv _ _ _))
      have h3 := QRat.mul_le_mul_of_nonneg_left hPB_nn hV_le
      have h4 : PB * (QRat.ofNat (a * a * (a * a)) * PB) ≈q QRat.ofNat (a * a * (a * a)) * (PB * PB) :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _))
            (QRat.mul_assoc_eqv _ _ _))
      have hPB2 : PB * PB ≤ QRat.ofNat (2 * M * b) * QRat.ofNat (2 * M * b) :=
        QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hPB_nn hParsevalB)
          (QRat.mul_le_mul_of_nonneg_right (qrat_ofNat_nonneg (2 * M * b)) hParsevalB)
      exact QRat.le_trans h1 (QRat.le_of_eqv_left h2
        (QRat.le_trans h3 (QRat.le_of_eqv_left h4
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (a * a * (a * a))) hPB2))))
    have hcomb : QRat.ofNat (400 * (M * M * (a * a) * (b * b * (b * b)))) ≤
                 QRat.ofNat (64 * (M * M * (a * a) * (b * b) * (a * a))) := by
      have hL := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 400) hS_lower
      have hR := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 16) h400S_le
      have hmid : QRat.ofNat 400 * (QRat.ofNat 16 * S.normSq) ≈q QRat.ofNat 16 * (QRat.ofNat 400 * S.normSq) :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _))
            (QRat.mul_assoc_eqv _ _ _))
      have hLeq : QRat.ofNat (400 * (M * M * (a * a) * (b * b * (b * b)))) ≈q
                  QRat.ofNat 400 * QRat.ofNat (M * M * (a * a) * (b * b * (b * b))) :=
        QRat.ofNat_mul_eqv _ _
      have hReq : QRat.ofNat 16 * (QRat.ofNat (a * a * (a * a)) * (QRat.ofNat (2 * M * b) * QRat.ofNat (2 * M * b))) ≈q
                  QRat.ofNat (64 * (M * M * (a * a) * (b * b) * (a * a))) := by
        unfold QRat.ofNat QRat.eqv
        change (16 * (((a * a * (a * a) : Nat) : Int) * (((2 * M * b : Nat) : Int) * ((2 * M * b : Nat) : Int)))) * 1 =
               ((64 * (M * M * (a * a) * (b * b) * (a * a)) : Nat) : Int) * 1
        simp only [Int.natCast_mul, Int.mul_one]; grind
      exact QRat.le_of_eqv_left hLeq (QRat.le_trans hL (QRat.le_of_eqv_left hmid (QRat.le_trans hR (QRat.le_of_eqv hReq))))
    have hnat_ineq := (QRat.ofNat_le_iff _ _).mp hcomb
    have hfac1 : 400 * (M * M * (a * a) * (b * b * (b * b))) = (400 * (b * b)) * (M * M * (a * a) * (b * b)) := by ac_rfl
    have hfac2 : 64 * (M * M * (a * a) * (b * b) * (a * a)) = (64 * (a * a)) * (M * M * (a * a) * (b * b)) := by ac_rfl
    rw [hfac1, hfac2] at hnat_ineq
    have hpos_fac : 0 < M * M * (a * a) * (b * b) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMpos hMpos) (Nat.mul_pos ha_pos ha_pos)) (Nat.mul_pos hb_pos hb_pos)
    have h400_le_64 : 400 * (b * b) ≤ 64 * (a * a) := Nat.le_of_mul_le_mul_right hnat_ineq hpos_fac
    have ha2_le_4b2 : a * a ≤ 4 * (b * b) := by
      have := Nat.mul_le_mul h2b_ge_a h2b_ge_a; grind
    have hbb_pos : 0 < b * b := Nat.mul_pos hb_pos hb_pos
    omega
  -- Step 6: Dirichlet Pigeonhole + Shifted AP Chopping → Density Increment!
  rcases hex_freq with ⟨r', hr'1, hr'M, hGhat_big⟩
  let Q : Nat := 2048 * D * D * L
  have hQ_pos : 0 < Q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hQ_lt_M : Q < M := by
    have h4096L : 4096 * D * D * L ≤ Nat.sqrt N := by
      dsimp only [L]; exact Nat.mul_div_le (Nat.sqrt N) (4096 * D * D)
    have h2Q_eq : 2 * Q = 4096 * D * D * L := by dsimp only [Q]; grind
    have hQ_le_sN : 2 * Q ≤ Nat.sqrt N := by omega
    have hsN_le_N : Nat.sqrt N ≤ N := by
      have := Nat.sqrt_le N
      by_cases h0 : Nat.sqrt N = 0; · omega
      · have := Nat.mul_le_mul_right (Nat.sqrt N) (by omega : 1 ≤ Nat.sqrt N); omega
    omega
  -- (6a) Dirichlet Pigeonhole: `∃ d, 1 ≤ d ≤ Q ∧ |ω^{r' * d} - 1|^2 ≤ 256 / Q^2`!
  let bucket (j : Fin (Q + 1)) : Fin Q :=
    ⟨((j.val * r') % M) * Q / M, by
      have h1 : (j.val * r') % M < M := Nat.mod_lt _ hMpos
      have h2 : ((j.val * r') % M) * Q < M * Q := Nat.mul_lt_mul_of_pos_right h1 hQ_pos
      exact Nat.div_lt_of_lt_mul h2⟩
  rcases fin_pigeonhole bucket with ⟨j1, j2, hjlt, hbeq⟩
  let d : Nat := j2.val - j1.val
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hdQ : d ≤ Q := by have := j2.isLt; dsimp only [d]; omega
  have hω_dr_small : (ω.pow (r' * d) - QGauss.one).normSq ≤
      QRat.mkFrac 256 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
    let u1 := (j1.val * r') % M
    let u2 := (j2.val * r') % M
    have hbv := congrArg Fin.val hbeq
    dsimp only [bucket] at hbv
    have hu_diff : (if u1 ≤ u2 then u2 - u1 else u1 - u2) * Q < M := by
      have h1 := Nat.div_add_mod (u1 * Q) M
      have h2 := Nat.div_add_mod (u2 * Q) M
      have hr1 := Nat.mod_lt (u1 * Q) hMpos
      have hr2 := Nat.mod_lt (u2 * Q) hMpos
      dsimp only [u1, u2] at *
      rw [hbv] at h1
      split
      · rw [Nat.sub_mul]; omega
      · rw [Nat.sub_mul]; omega
    -- Compute `rem = (r' * d) % M`: either `rem = u2 - u1` (if `u1 ≤ u2`) or `rem = M - (u1 - u2)` (if `u2 < u1`)!
    let rem := (r' * d) % M
    have hrem_eq : rem = if u1 ≤ u2 then u2 - u1 else M - (u1 - u2) := by
      have hadd : j1.val * r' + r' * d = j2.val * r' := by
        dsimp only [d]; rw [Nat.mul_comm r' (j2.val - j1.val), ← Nat.add_mul]; congr 1; omega
      have hmod : (u1 + rem) % M = u2 := by
        dsimp only [u1, u2, rem]
        rw [← Nat.add_mod, hadd]
      have hlt1 : u1 < M := Nat.mod_lt _ hMpos
      have hlt2 : u2 < M := Nat.mod_lt _ hMpos
      have hltr : rem < M := Nat.mod_lt _ hMpos
      split
      · next hle =>
        by_cases hsum : u1 + rem < M
        · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
        · have hsub : (u1 + rem) % M = u1 + rem - M := by
            have hr : u1 + rem = (u1 + rem - M) + M := by omega
            calc (u1 + rem) % M = ((u1 + rem - M) + M) % M := congrArg (· % M) hr
              _ = u1 + rem - M := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      · next hgt =>
        by_cases hsum : u1 + rem < M
        · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
        · have hsub : (u1 + rem) % M = u1 + rem - M := by
            have hr : u1 + rem = (u1 + rem - M) + M := by omega
            calc (u1 + rem) % M = ((u1 + rem - M) + M) % M := congrArg (· % M) hr
              _ = u1 + rem - M := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
    let qdr := (r' * d) / M
    have hqdr_le : qdr + 1 ≤ Q + 1 := by
      dsimp only [qdr]
      have h1 : r' * d < M * Q + M := by
        have := Nat.mul_le_mul (Nat.le_of_lt hr'M) hdQ; omega
      have h2 : r' * d / M < Q + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_add, Nat.mul_one]; exact h1)
      omega
    have hdiv_dr := Nat.div_add_mod (r' * d) M
    -- Helper: for ANY `δ` with `δ * Q < M`, `|ω^δ - 1|^2 ≤ 64 / Q^2`!
    have hsmall_delta (δ : Nat) (hδ : δ * Q < M) :
        (ω.pow δ - QGauss.one).normSq ≤ QRat.mkFrac 64 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
      have h1 := unit_pow_sub_one_le hω_norm δ
      have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (δ * δ)) hω_step
      have h3 : QRat.ofNat (δ * δ) * QRat.mkFrac 64 (M * M) (Nat.mul_pos hMpos hMpos) ≤
                QRat.mkFrac 64 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
        change (((δ * δ : Nat) : Int) * 64) * ((Q * Q : Nat) : Int) ≤ 64 * ((1 * (M * M) : Nat) : Int)
        have hnat : δ * δ * 64 * (Q * Q) ≤ 64 * (M * M) := by
          have hsq := Nat.mul_le_mul (Nat.le_of_lt hδ) (Nat.le_of_lt hδ)
          calc δ * δ * 64 * (Q * Q) = 64 * ((δ * Q) * (δ * Q)) := by ac_rfl
            _ ≤ 64 * (M * M) := Nat.mul_le_mul_left 64 hsq
        simp only [Nat.one_mul]; exact_mod_cast hnat
      exact QRat.le_trans h1 (QRat.le_trans h2 h3)
    -- Helper: for ANY `k ≤ Q + 1`, `|ω^{k * M} - 1|^2 ≤ 64 / Q^2`!
    have hsmall_per (k : Nat) (hk : k ≤ Q + 1) :
        (ω.pow (k * M) - QGauss.one).normSq ≤ QRat.mkFrac 64 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
      have hkm : ω.pow (k * M) ≈g (ω.pow M).pow k := by
        rw [Nat.mul_comm k M]; exact pow_mul_eqv ω M k
      have h1 := QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr hkm (eqv_refl _)))
        (unit_pow_sub_one_le (pow_normSq_one hω_norm M) k)
      have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (k * k)) hω_per
      have h3 : QRat.ofNat (k * k) * QRat.mkFrac 4 K hK_pos ≤
                QRat.mkFrac 64 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
        change (((k * k : Nat) : Int) * 4) * ((Q * Q : Nat) : Int) ≤ 64 * ((1 * K : Nat) : Int)
        have hkM : k ≤ M := by omega
        have hnat : k * k * 4 * (Q * Q) ≤ 64 * K := by
          have h1' : k * k ≤ M2 := Nat.mul_le_mul hkM hkM
          have h2' : Q * Q ≤ M2 := Nat.mul_le_mul (Nat.le_of_lt hQ_lt_M) (Nat.le_of_lt hQ_lt_M)
          have hM4_K : M4 ≤ K := by
            dsimp only [K, M12, M8]
            have : 1 ≤ 1024 * (M4 * M4) * M2 :=
              Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hM4_pos hM4_pos)) hM2_pos
            have := Nat.mul_le_mul_left M4 this; grind
          calc k * k * 4 * (Q * Q) = 4 * (k * k * (Q * Q)) := by ac_rfl
            _ ≤ 4 * (M2 * M2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1' h2')
            _ = 4 * M4 := rfl
            _ ≤ 64 * K := Nat.mul_le_mul (by omega) hM4_K
        simp only [Nat.one_mul]; exact_mod_cast hnat
      exact QRat.le_trans h1 (QRat.le_trans h2 h3)
    have h2_64 : QRat.ofNat 2 * QRat.mkFrac 64 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) +
                 QRat.ofNat 2 * QRat.mkFrac 64 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) ≤
                 QRat.mkFrac 256 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
      change ((2 * 64) * ((1 * (Q * Q) : Nat) : Int) + (2 * 64) * ((1 * (Q * Q) : Nat) : Int)) * ((Q * Q : Nat) : Int) ≤
             256 * (((1 * (Q * Q)) * (1 * (Q * Q)) : Nat) : Int)
      simp only [Int.natCast_mul, Nat.one_mul]; grind
    by_cases hle12 : u1 ≤ u2
    · -- Case A: `rem = u2 - u1`, `rem * Q < M`, `r' * d = qdr * M + rem`!
      have hrem_lt : rem * Q < M := by rw [hrem_eq]; simp only [hle12, ↓reduceIte] at hu_diff ⊢; exact hu_diff
      have hsp : ω.pow (r' * d) - QGauss.one ≈g
                 ω.pow (qdr * M) * (ω.pow rem - QGauss.one) + (ω.pow (qdr * M) - QGauss.one) := by
        have h1 : ω.pow (r' * d) ≈g ω.pow (qdr * M) * ω.pow rem := by
          have : r' * d = qdr * M + rem := by dsimp only [qdr, rem]; rw [Nat.mul_comm qdr M]; exact hdiv_dr.symm
          rw [this]; exact pow_add_eqv ω (qdr * M) rem
        have h2 : ω.pow (qdr * M) * (ω.pow rem - QGauss.one) ≈g ω.pow (qdr * M) * ω.pow rem - ω.pow (qdr * M) :=
          eqv_trans (mul_sub_eqv _ _ _) (eqv_sub_congr (eqv_refl _) (mul_one_eqv _))
        have qs (x y z : QRat) : (x - y) + (y - z) ≈q x - z := by
          refine QRat.eqv_trans (QRat.add_assoc_eqv x (-y) (y + -z)) ?_
          refine QRat.eqv_add_congr (QRat.eqv_refl x) ?_
          refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv (-y) y (-z))) ?_
          exact QRat.eqv_trans (QRat.eqv_add_congr
            (QRat.eqv_trans (QRat.add_comm_eqv (-y) y) (QRat.add_neg_eqv y)) (QRat.eqv_refl _))
            (QRat.zero_add_eqv (-z))
        have htele : (ω.pow (qdr * M) * ω.pow rem - ω.pow (qdr * M)) + (ω.pow (qdr * M) - QGauss.one) ≈g
                     ω.pow (qdr * M) * ω.pow rem - QGauss.one := ⟨qs _ _ _, qs _ _ _⟩
        exact eqv_symm (eqv_trans (eqv_add_congr h2 (eqv_refl _))
          (eqv_trans htele (eqv_sub_congr (eqv_symm h1) (eqv_refl _))))
      have hpar := QRat.le_of_eqv_left (QGauss.normSq_congr hsp)
        (QGauss.normSq_add_le (ω.pow (qdr * M) * (ω.pow rem - QGauss.one)) (ω.pow (qdr * M) - QGauss.one))
      have hn1 : (ω.pow (qdr * M) * (ω.pow rem - QGauss.one)).normSq ≈q (ω.pow rem - QGauss.one).normSq :=
        QRat.eqv_trans (QGauss.normSq_mul _ _)
          (QRat.eqv_trans (QRat.eqv_mul_congr (pow_normSq_one hω_norm _) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
      exact QRat.le_trans hpar (QRat.le_trans
        (QRat.add_le_add
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2)
            (QRat.le_of_eqv_left hn1 (hsmall_delta rem hrem_lt)))
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (hsmall_per qdr (by omega))))
        h2_64)
    · -- Case B: `δ = u1 - u2`, `δ * Q < M`, `r' * d + δ = (qdr + 1) * M`!
      let δ := u1 - u2
      have hδ_lt : δ * Q < M := by simp only [hle12, ↓reduceIte] at hu_diff; exact hu_diff
      have hsum_per : r' * d + δ = (qdr + 1) * M := by
        have hr : rem = M - δ := by rw [hrem_eq]; simp only [hle12, ↓reduceIte]; rfl
        have hlt1 : u1 < M := Nat.mod_lt _ hMpos
        dsimp only [qdr, rem, δ] at hr hdiv_dr ⊢
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r' * d / M) M]; omega
      have hmulδ : (ω.pow (r' * d) - QGauss.one) * ω.pow δ ≈g
                   (ω.pow ((qdr + 1) * M) - QGauss.one) - (ω.pow δ - QGauss.one) := by
        have h1 : (ω.pow (r' * d) - QGauss.one) * ω.pow δ ≈g ω.pow ((qdr + 1) * M) - ω.pow δ := by
          refine eqv_trans (sub_mul_eqv _ _ _) ?_
          exact eqv_sub_congr (eqv_trans (eqv_symm (pow_add_eqv ω (r' * d) δ)) (by rw [hsum_per]; exact eqv_refl _))
            (one_mul_eqv _)
        have qs (x y z : QRat) : (x - z) - (y - z) ≈q x - y := by
          have hna : -(y - z) ≈q -y + z := by
            unfold QRat.eqv
            change (-(y.num * (z.den : Int) + (-z.num) * (y.den : Int))) * ((y.den * z.den : Nat) : Int) =
                   ((-y.num) * (z.den : Int) + z.num * (y.den : Int)) * ((y.den * z.den : Nat) : Int)
            congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) hna) ?_
          refine QRat.eqv_trans (QRat.add_assoc_eqv x (-z) (-y + z)) ?_
          refine QRat.eqv_add_congr (QRat.eqv_refl x) ?_
          refine QRat.eqv_trans (QRat.add_comm_eqv (-z) (-y + z)) ?_
          refine QRat.eqv_trans (QRat.add_assoc_eqv (-y) z (-z)) ?_
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_neg_eqv z)) (QRat.add_zero_eqv (-y))
        exact eqv_trans h1 (eqv_symm ⟨qs _ _ _, qs _ _ _⟩)
      have hn_eq : (ω.pow (r' * d) - QGauss.one).normSq ≈q
                   ((ω.pow ((qdr + 1) * M) - QGauss.one) - (ω.pow δ - QGauss.one)).normSq :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_one_eqv _))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (pow_normSq_one hω_norm δ)))
            (QRat.eqv_trans (QRat.eqv_symm (QGauss.normSq_mul _ _)) (QGauss.normSq_congr hmulδ)))
      have hpar := normSq_sub_le (ω.pow ((qdr + 1) * M) - QGauss.one) (ω.pow δ - QGauss.one)
      exact QRat.le_of_eqv_left hn_eq (QRat.le_trans hpar (QRat.le_trans
        (QRat.add_le_add
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (hsmall_per (qdr + 1) hqdr_le))
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (hsmall_delta δ hδ_lt)))
        h2_64))
  -- (6b) Bound `8192 * D^2 * (L * d) ≤ N` and `8192 * L * d * N ≤ a * a`!
  have hLd_bound : 8192 * (D * D) * (L * d) ≤ N := by
    have h4096L : 4096 * D * D * L ≤ Nat.sqrt N := by
      dsimp only [L]; exact Nat.mul_div_le (Nat.sqrt N) (4096 * D * D)
    have hsq : (4096 * D * D * L) * (4096 * D * D * L) ≤ N :=
      Nat.le_trans (Nat.mul_le_mul h4096L h4096L) hsN_sq
    have h1 : L * d ≤ 2048 * D * D * L * L := by
      have := Nat.mul_le_mul_left L hdQ; dsimp only [Q] at this; grind
    calc 8192 * (D * D) * (L * d)
        ≤ 8192 * (D * D) * (2048 * D * D * L * L) := Nat.mul_le_mul_left _ h1
      _ = (4096 * D * D * L) * (4096 * D * D * L) := by grind
      _ ≤ N := hsq
  have hLd_lt_N : L * d < N := by
    have h1 : 1 ≤ 8192 * (D * D) := by have : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega); omega
    have h2 : L * d ≤ 8192 * (D * D) * (L * d) := by have := Nat.mul_le_mul_right (L * d) h1; simpa using this
    have h3 : 2 ≤ 8192 * (D * D) := by have : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega); omega
    have hpos : 0 < L * d := Nat.mul_pos (by omega) (by omega)
    have h4 : 2 * (L * d) ≤ 8192 * (D * D) * (L * d) := Nat.mul_le_mul_right _ h3
    omega
  have hLdN_le_a2 : 8192 * (L * d) * N ≤ a * a := by
    have hD2_pos : 0 < D * D := Nat.mul_pos (by omega) (by omega)
    have h1 : (8192 * (L * d) * N) * (D * D) ≤ (a * a) * (D * D) := by
      calc (8192 * (L * d) * N) * (D * D) = (8192 * (D * D) * (L * d)) * N := by ac_rfl
        _ ≤ N * N := Nat.mul_le_mul_right N hLd_bound
        _ ≤ (D * a) * (D * a) := Nat.mul_le_mul hdens hdens
        _ = (a * a) * (D * D) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h1 hD2_pos
  -- (6c) Shifted progression sums `SP(x) = ∑_{t < L} Gext(x + t * d)` and Fourier correlation `W = ∑_{x < N} SP(x) ω^{r' x}`!
  let Gext (u : Nat) : Int := if h : u < N then G ⟨u, h⟩ else 0
  let SP (x : Fin N) : Int := intSum (fun t : Fin L => Gext (x.val + t.val * d))
  let W : QGauss := gsum (fun x : Fin N => QGauss.ofQRat (QRat.ofInt (SP x)) * ω.pow (r' * x.val))
  -- Prove `|W - L * Ghat r'|^2 ≤ L^2 * a^4 / 4096`!
  have hW_approx : QRat.ofNat 4096 * (W - QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq ≤
                   QRat.ofNat (L * L * (a * a * (a * a))) := by
    -- Express `W - L * Ghat r' ≈g ∑_{t < L} (I_t - Ghat r')`!
    let It (t : Fin L) : QGauss :=
      gsum (fun x : Fin N => QGauss.ofQRat (QRat.ofInt (Gext (x.val + t.val * d))) * ω.pow (r' * x.val))
    have hW_eq : W ≈g gsum It := by
      have hpt (x : Fin N) :
          QGauss.ofQRat (QRat.ofInt (SP x)) * ω.pow (r' * x.val) ≈g
          gsum (fun t : Fin L => QGauss.ofQRat (QRat.ofInt (Gext (x.val + t.val * d))) * ω.pow (r' * x.val)) := by
        have hofI : ∀ (n : Nat) (f : Fin n → Int),
            gsum (fun i => QGauss.ofQRat (QRat.ofInt (f i))) ≈g QGauss.ofQRat (QRat.ofInt (intSum f)) := by
          intro n f; induction n with
          | zero => exact eqv_refl _
          | succ n ihn =>
            simp only [gsum, intSum]
            exact eqv_trans (eqv_add_congr (ihn (fun i => f i.castSucc)) (eqv_refl _)) (qg_ofInt_add _ _)
        exact eqv_trans (eqv_mul_congr (eqv_symm (hofI L _)) (eqv_refl _)) (eqv_symm (gsum_mul_right _ _))
      exact eqv_trans (gsum_congr hpt) (gsum_swap _)
    have hLG : QGauss.ofQRat (QRat.ofNat L) * Ghat r' ≈g gsum (fun _ : Fin L => Ghat r') := by
      have h1 : gsum (fun _ : Fin L => QGauss.one) ≈g QGauss.ofQRat (QRat.ofNat L) := by
        constructor
        · rw [gsum_re]; exact QRat.eqv_trans (qsum_const 1) (QRat.mul_one_eqv _)
        · rw [gsum_im]; exact qsum_zero
      exact eqv_trans (eqv_mul_congr (eqv_symm h1) (eqv_refl _))
        (eqv_trans (eqv_symm (gsum_mul_right _ _)) (gsum_congr (fun _ => one_mul_eqv _)))
    -- For each `t : Fin L`, reindex `It t` via `y = x + t * d` (`t * d < N`):
    have hIt_err (t : Fin L) :
        QRat.ofNat 4096 * (It t - Ghat r').normSq ≤ QRat.ofNat (a * a * (a * a)) := by
      have htd_lt : t.val * d < N :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt t.isLt)) hLd_lt_N
      -- Exact reindexing identity: `It t ≈g (ω^{r'*t*d}).conj * (Ghat r' - Bt)` where `Bt = ∑_{y < t*d} G y * ω^{r' y}`!
      let Bt : QGauss := gsum (fun y : Fin (t.val * d) =>
        QGauss.ofQRat (QRat.ofInt (G ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩)) * ω.pow (r' * y.val))
      have hreindex : It t ≈g (ω.pow (r' * (t.val * d))).conj * (Ghat r' - Bt) := by
        -- Split `Ghat r' = ∑_{y < t*d} ... + ∑_{x < N - t*d} ...`!
        have hsplit_gsum : ∀ (m k : Nat) (f : Fin (m + k) → QGauss),
            gsum f ≈g gsum (fun i : Fin m => f ⟨i.val, by omega⟩) +
                      gsum (fun j : Fin k => f ⟨m + j.val, by omega⟩) := by
          intro m k
          induction k with
          | zero => intro f; simp only [gsum]; exact eqv_symm (add_zero_eqv _)
          | succ k ihk =>
            intro f
            simp only [gsum]
            refine eqv_trans (eqv_add_congr (ihk (fun i : Fin (m + k) => f i.castSucc)) (eqv_refl _)) ?_
            exact add_assoc_eqv _ _ _
        have hN_eq : t.val * d + (N - t.val * d) = N := by omega
        let tail : QGauss := gsum (fun x : Fin (N - t.val * d) =>
          QGauss.ofQRat (QRat.ofInt (G ⟨x.val + t.val * d, by omega⟩)) * ω.pow (r' * (x.val + t.val * d)))
        have hGhat_split : Ghat r' ≈g Bt + tail := by
          have hgen : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → QGauss) (f2 : Fin n2 → QGauss),
              (∀ i : Fin n1, f1 i ≈g f2 ⟨i.val, by omega⟩) → gsum f1 ≈g gsum f2 := by
            intro n1 n2 h; subst h; intro f1 f2 hf; exact gsum_congr hf
          let f2 : Fin (t.val * d + (N - t.val * d)) → QGauss :=
            fun y => QGauss.ofQRat (QRat.ofInt (G ⟨y.val, by omega⟩)) * ω.pow (r' * y.val)
          have h1 := hgen N (t.val * d + (N - t.val * d)) hN_eq.symm
            (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * ω.pow (r' * y.val)) f2 (fun _ => eqv_refl _)
          refine eqv_trans h1 (eqv_trans (hsplit_gsum (t.val * d) (N - t.val * d) f2) ?_)
          refine eqv_add_congr (gsum_congr (fun _ => eqv_refl _)) (gsum_congr (fun x => ?_))
          dsimp only [f2]
          have hadd : t.val * d + x.val = x.val + t.val * d := Nat.add_comm _ _
          have hfin_eq : (⟨t.val * d + x.val, by omega⟩ : Fin N) = ⟨x.val + t.val * d, by omega⟩ := Fin.ext hadd
          rw [hfin_eq, hadd]; exact eqv_refl _
        -- Also `It t` drops terms `x ≥ N - t * d` (where `Gext = 0`)!
        have hIt_trunc : It t ≈g gsum (fun x : Fin (N - t.val * d) =>
            QGauss.ofQRat (QRat.ofInt (G ⟨x.val + t.val * d, by omega⟩)) * ω.pow (r' * x.val)) := by
          have hgen : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → QGauss) (f2 : Fin n2 → QGauss),
              (∀ i : Fin n1, f1 i ≈g f2 ⟨i.val, by omega⟩) → gsum f1 ≈g gsum f2 := by
            intro n1 n2 h; subst h; intro f1 f2 hf; exact gsum_congr hf
          have hN_eq2 : (N - t.val * d) + t.val * d = N := by omega
          let f2 : Fin ((N - t.val * d) + t.val * d) → QGauss :=
            fun x => QGauss.ofQRat (QRat.ofInt (Gext (x.val + t.val * d))) * ω.pow (r' * x.val)
          have h1 := hgen N ((N - t.val * d) + t.val * d) hN_eq2.symm _ f2 (fun _ => eqv_refl _)
          have hzero_hi : gsum (fun j : Fin (t.val * d) => f2 ⟨(N - t.val * d) + j.val, by omega⟩) ≈g QGauss.zero := by
            refine eqv_trans (gsum_congr (fun j => ?_)) (gsum_zero_eqv _)
            dsimp only [f2, Gext]
            have hnot : ¬ ((N - t.val * d) + j.val + t.val * d < N) := by omega
            simp only [hnot, ↓reduceDIte]
            exact zero_mul_eqv _
          refine eqv_trans h1 (eqv_trans (hsplit_gsum (N - t.val * d) (t.val * d) f2) ?_)
          refine eqv_trans (eqv_add_congr (gsum_congr (fun x => ?_)) hzero_hi) (add_zero_eqv _)
          dsimp only [f2, Gext]
          have hlt : x.val + t.val * d < N := by omega
          simp only [hlt, ↓reduceDIte]; exact eqv_refl _
        -- Now `(ω^{r'*(t*d)}).conj * tail ≈g It t`!
        have htail_eq : (ω.pow (r' * (t.val * d))).conj * tail ≈g
            gsum (fun x : Fin (N - t.val * d) =>
              QGauss.ofQRat (QRat.ofInt (G ⟨x.val + t.val * d, by omega⟩)) * ω.pow (r' * x.val)) := by
          refine eqv_trans (eqv_symm (gsum_mul_left _ _)) (gsum_congr (fun x => ?_))
          refine eqv_trans (eqv_symm (mul_assoc_eqv _ _ _)) ?_
          refine eqv_trans (eqv_mul_congr (mul_comm_eqv _ _) (eqv_refl _)) ?_
          refine eqv_trans (mul_assoc_eqv _ _ _) (eqv_mul_congr (eqv_refl _) ?_)
          rw [Nat.mul_add]
          refine eqv_trans (eqv_mul_congr (eqv_refl _) (pow_add_eqv ω (r' * x.val) (r' * (t.val * d)))) ?_
          refine eqv_trans (eqv_symm (mul_assoc_eqv _ _ _)) ?_
          refine eqv_trans (eqv_mul_congr (mul_comm_eqv _ _) (eqv_refl _)) ?_
          refine eqv_trans (mul_assoc_eqv _ _ _) ?_
          refine eqv_trans (eqv_mul_congr (eqv_refl _)
            (eqv_trans (mul_comm_eqv _ _) (qg_mul_conj_one (pow_normSq_one hω_norm _)))) ?_
          exact mul_one_eqv _
        -- And `Ghat r' - Bt ≈g tail`!
        have hGB_tail : Ghat r' - Bt ≈g tail := by
          have qs (a b : QRat) : (a + b) - a ≈q b := by
            refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv a b) (QRat.eqv_refl (-a))) ?_
            refine QRat.eqv_trans (QRat.add_assoc_eqv b a (-a)) ?_
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl b) (QRat.add_neg_eqv a)) (QRat.add_zero_eqv b)
          exact eqv_trans (eqv_sub_congr hGhat_split (eqv_refl Bt)) ⟨qs _ _, qs _ _⟩
        exact eqv_trans hIt_trunc (eqv_symm (eqv_trans (eqv_mul_congr (eqv_refl _) hGB_tail) htail_eq))
      -- Split `It t - Ghat r' ≈g ((ω^{r'td}).conj - 1) * Ghat r' - (ω^{r'td}).conj * Bt`!
      have hdiff_t : It t - Ghat r' ≈g
          ((ω.pow (r' * (t.val * d))).conj - QGauss.one) * Ghat r' - (ω.pow (r' * (t.val * d))).conj * Bt := by
        refine eqv_trans (eqv_sub_congr hreindex (eqv_refl _)) ?_
        refine eqv_trans (eqv_sub_congr (mul_sub_eqv _ _ _) (eqv_refl _)) ?_
        have hrearr (A B C : QGauss) : (A - B) - C ≈g (A - C) - B := by
          have qs (a b c : QRat) : (a - b) - c ≈q (a - c) - b :=
            QRat.eqv_trans (QRat.add_assoc_eqv a (-b) (-c))
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl a) (QRat.add_comm_eqv (-b) (-c)))
                (QRat.eqv_symm (QRat.add_assoc_eqv a (-c) (-b))))
          exact ⟨qs _ _ _, qs _ _ _⟩
        refine eqv_trans (hrearr _ _ _) (eqv_sub_congr ?_ (eqv_refl _))
        exact eqv_symm (eqv_trans (sub_mul_eqv _ _ _) (eqv_sub_congr (eqv_refl _) (one_mul_eqv _)))
      -- Bound both pieces by `a^4 / 16384`!
      have hpiece1_2 : QRat.ofNat 16384 * (((ω.pow (r' * (t.val * d))).conj - QGauss.one) * Ghat r').normSq ≤
                       QRat.ofNat (a * a * (a * a)) := by
        have hconj1 : ((ω.pow (r' * (t.val * d))).conj - QGauss.one).normSq ≈q
                      (ω.pow (r' * (t.val * d)) - QGauss.one).normSq :=
          qg_conj_sub_one_normSq _
        have hphase : (ω.pow (r' * (t.val * d)) - QGauss.one).normSq ≤
                      QRat.mkFrac (256 * (L * L)) (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
          have hpow : ω.pow (r' * (t.val * d)) ≈g (ω.pow (r' * d)).pow t.val := by
            have : r' * (t.val * d) = (r' * d) * t.val := by ac_rfl
            rw [this]; exact pow_mul_eqv ω (r' * d) t.val
          have hlip := unit_pow_sub_one_le (pow_normSq_one hω_norm (r' * d)) t.val
          have htle : t.val * t.val ≤ L * L := Nat.mul_le_mul (Nat.le_of_lt t.isLt) (Nat.le_of_lt t.isLt)
          have h1 := QRat.le_of_eqv_left (QGauss.normSq_congr (eqv_sub_congr hpow (eqv_refl _))) hlip
          have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (t.val * t.val)) hω_dr_small
          have h3 := QRat.mul_le_mul_of_nonneg_right
            (qrat_mkFrac_nonneg 256 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) (by omega))
            ((QRat.ofNat_le_iff _ _).mpr htle)
          have h4 : QRat.ofNat (L * L) * QRat.mkFrac 256 (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) ≈q
                    QRat.mkFrac (256 * (L * L)) (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) := by
            unfold QRat.mkFrac QRat.eqv
            change (((L * L : Nat) : Int) * 256) * ((Q * Q : Nat) : Int) =
                   ((256 * (L * L) : Nat) : Int) * ((1 * (Q * Q) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
          exact QRat.le_trans h1 (QRat.le_trans h2 (QRat.le_trans h3 (QRat.le_of_eqv h4)))
        have hGhat_N4 : (Ghat r').normSq ≤ QRat.ofNat (N * N * (N * N)) := by
          have hcs := QGauss.normSq_gsum_le (fun y : Fin N => QGauss.ofQRat (QRat.ofInt (G y)) * ω.pow (r' * y.val))
          have hpt (y : Fin N) : (QGauss.ofQRat (QRat.ofInt (G y)) * ω.pow (r' * y.val)).normSq ≤ QRat.ofNat (N * N) :=
            QRat.le_of_eqv_left (qg_normSq_mul_unit (pow_normSq_one hω_norm (r' * y.val)))
              (qg_ofInt_normSq_le (G y) N (hG_abs y))
          have hsum := QRat.le_trans (qsum_le_qsum hpt) (QRat.le_of_eqv (qsum_const _))
          have hfin : QRat.ofNat N * (QRat.ofNat N * QRat.ofNat (N * N)) ≈q QRat.ofNat (N * N * (N * N)) := by
            unfold QRat.ofNat QRat.eqv
            change ((N : Int) * ((N : Int) * ((N * N : Nat) : Int))) * 1 = ((N * N * (N * N) : Nat) : Int) * 1
            rw [Int.mul_one, Int.mul_one, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; ac_rfl
          exact QRat.le_trans hcs (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum)
            (QRat.le_of_eqv hfin))
        have hprod := QRat.le_of_eqv_left (QRat.eqv_trans (QGauss.normSq_mul _ _) (QRat.eqv_mul_congr hconj1 (QRat.eqv_refl _)))
          (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (QGauss.normSq_nonneg _) hGhat_N4)
            (QRat.mul_le_mul_of_nonneg_right (qrat_ofNat_nonneg (N * N * (N * N))) hphase))
        have hmul16 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 16384) hprod
        have hcheck : QRat.ofNat 16384 * (QRat.mkFrac (256 * (L * L)) (Q * Q) (Nat.mul_pos hQ_pos hQ_pos) *
                      QRat.ofNat (N * N * (N * N))) ≤ QRat.ofNat (a * a * (a * a)) := by
          change (16384 * (((256 * (L * L) : Nat) : Int) * ((N * N * (N * N) : Nat) : Int))) * 1 ≤
                 ((a * a * (a * a) : Nat) : Int) * ((1 * ((Q * Q) * 1) : Nat) : Int)
          have hN4 : N * N * (N * N) ≤ (D * D * (D * D)) * (a * a * (a * a)) := by
            have hN2 : N * N ≤ (D * D) * (a * a) := by
              calc N * N ≤ (D * a) * (D * a) := Nat.mul_le_mul hdens hdens
                _ = (D * D) * (a * a) := by ac_rfl
            calc N * N * (N * N) ≤ ((D * D) * (a * a)) * ((D * D) * (a * a)) := Nat.mul_le_mul hN2 hN2
              _ = (D * D * (D * D)) * (a * a * (a * a)) := by ac_rfl
          have hnat : 16384 * (256 * (L * L) * (N * N * (N * N))) ≤ a * a * (a * a) * (Q * Q) := by
            have hQ2 : Q * Q = 4194304 * (D * D * (D * D)) * (L * L) := by dsimp only [Q]; grind
            rw [hQ2]
            calc 16384 * (256 * (L * L) * (N * N * (N * N)))
                ≤ 16384 * (256 * (L * L) * ((D * D * (D * D)) * (a * a * (a * a)))) :=
                  Nat.mul_le_mul_left 16384 (Nat.mul_le_mul_left _ hN4)
              _ = a * a * (a * a) * (4194304 * (D * D * (D * D)) * (L * L)) := by grind
          rw [Int.mul_one, Nat.one_mul, Nat.mul_one]
          have hcast : (16384 : Int) * (((256 * (L * L) : Nat) : Int) * ((N * N * (N * N) : Nat) : Int)) =
                       ((16384 * (256 * (L * L) * (N * N * (N * N))) : Nat) : Int) := by
            have h16 : (16384 : Int) = ((16384 : Nat) : Int) := rfl
            rw [h16, ← Int.natCast_mul, ← Int.natCast_mul]
          rw [hcast, ← Int.natCast_mul]
          exact Int.ofNat_le.mpr hnat
        exact QRat.le_trans hmul16 hcheck
      have hpiece2_2 : QRat.ofNat 16384 * (((ω.pow (r' * (t.val * d))).conj * Bt).normSq) ≤
                       QRat.ofNat (a * a * (a * a)) := by
        have hBt_le : Bt.normSq ≤ QRat.ofNat ((L * d) * (L * d) * (N * N)) := by
          have hcs := QGauss.normSq_gsum_le (fun y : Fin (t.val * d) =>
            QGauss.ofQRat (QRat.ofInt (G ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩)) * ω.pow (r' * y.val))
          have hpt (y : Fin (t.val * d)) :
              (QGauss.ofQRat (QRat.ofInt (G ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩)) * ω.pow (r' * y.val)).normSq ≤
              QRat.ofNat (N * N) :=
            QRat.le_of_eqv_left (qg_normSq_mul_unit (pow_normSq_one hω_norm (r' * y.val)))
              (qg_ofInt_normSq_le _ N (hG_abs ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩))
          have hsum := QRat.le_trans (qsum_le_qsum hpt) (QRat.le_of_eqv (qsum_const _))
          have htd_le : t.val * d ≤ L * d := Nat.mul_le_mul_right d (Nat.le_of_lt t.isLt)
          have hfin : QRat.ofNat (t.val * d) * (QRat.ofNat (t.val * d) * QRat.ofNat (N * N)) ≤
                      QRat.ofNat ((L * d) * (L * d) * (N * N)) := by
            have heq : QRat.ofNat (t.val * d) * (QRat.ofNat (t.val * d) * QRat.ofNat (N * N)) ≈q
                       QRat.ofNat ((t.val * d) * (t.val * d) * (N * N)) := by
              unfold QRat.ofNat QRat.eqv
              change (((t.val * d : Nat) : Int) * (((t.val * d : Nat) : Int) * ((N * N : Nat) : Int))) * 1 =
                     (((t.val * d) * (t.val * d) * (N * N) : Nat) : Int) * 1
              rw [Int.mul_one, Int.mul_one, Int.natCast_mul, Int.natCast_mul]; ac_rfl
            exact QRat.le_of_eqv_left heq
              ((QRat.ofNat_le_iff _ _).mpr (Nat.mul_le_mul_right (N * N) (Nat.mul_le_mul htd_le htd_le)))
          exact QRat.le_trans hcs (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (t.val * d)) hsum) hfin)
        have hunit : ((ω.pow (r' * (t.val * d))).conj * Bt).normSq ≈q Bt.normSq :=
          QRat.eqv_trans (QGauss.normSq_mul _ _)
            (QRat.eqv_trans (QRat.eqv_mul_congr
              (QRat.eqv_trans (QGauss.normSq_conj _) (pow_normSq_one hω_norm _)) (QRat.eqv_refl _))
              (QRat.one_mul_eqv _))
        have hnat : 16384 * ((L * d) * (L * d) * (N * N)) ≤ a * a * (a * a) := by
          have hsq := Nat.mul_le_mul hLdN_le_a2 hLdN_le_a2
          have hrew : (8192 * (L * d) * N) * (8192 * (L * d) * N) =
                      4096 * (16384 * ((L * d) * (L * d) * (N * N))) := by grind
          rw [hrew] at hsq
          exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsq
        exact QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) hunit)
          (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 16384) hBt_le)
            (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.ofNat_mul_eqv _ _)) ((QRat.ofNat_le_iff _ _).mpr hnat)))
      have hpar := QRat.le_of_eqv_left (QGauss.normSq_congr hdiff_t) (normSq_sub_le _ _)
      have h8 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 8192) hpar
      have hdist : QRat.ofNat 8192 * (QRat.ofNat 2 * (((ω.pow (r' * (t.val * d))).conj - QGauss.one) * Ghat r').normSq +
                   QRat.ofNat 2 * ((ω.pow (r' * (t.val * d))).conj * Bt).normSq) ≈q
                   QRat.ofNat 16384 * (((ω.pow (r' * (t.val * d))).conj - QGauss.one) * Ghat r').normSq +
                   QRat.ofNat 16384 * ((ω.pow (r' * (t.val * d))).conj * Bt).normSq := by
        refine QRat.eqv_trans (QRat.mul_add_eqv _ _ _) (QRat.eqv_add_congr ?_ ?_)
        · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
            (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 8192 2)) (QRat.eqv_refl _))
        · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
            (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 8192 2)) (QRat.eqv_refl _))
      have h8le := QRat.le_trans h8 (QRat.le_of_eqv_left hdist (QRat.add_le_add hpiece1_2 hpiece2_2))
      exact qrat_8192z_le_2a4 (a * a * (a * a)) _ h8le
    -- Sum `hIt_err` over `t : Fin L` using `normSq_gsum_le`!
    have hdiff_W : W - QGauss.ofQRat (QRat.ofNat L) * Ghat r' ≈g gsum (fun t : Fin L => It t - Ghat r') :=
      eqv_trans (eqv_sub_congr hW_eq hLG) (eqv_symm (gsum_sub _ _))
    have hcs := QGauss.normSq_gsum_le (fun t : Fin L => It t - Ghat r')
    have hsum_4096 : QRat.ofNat 4096 * qsum (fun t : Fin L => (It t - Ghat r').normSq) ≤
                     QRat.ofNat L * QRat.ofNat (a * a * (a * a)) :=
      QRat.le_of_eqv_left (QRat.eqv_symm (qsum_mul_left _ _))
        (QRat.le_trans (qsum_le_qsum hIt_err) (QRat.le_of_eqv (qsum_const _)))
    have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4096)
      (QRat.le_of_eqv_left (QGauss.normSq_congr hdiff_W) hcs)
    have h2 : QRat.ofNat 4096 * (QRat.ofNat L * qsum (fun t : Fin L => (It t - Ghat r').normSq)) ≈q
              QRat.ofNat L * (QRat.ofNat 4096 * qsum (fun t : Fin L => (It t - Ghat r').normSq)) :=
      QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _))
          (QRat.mul_assoc_eqv _ _ _))
    have h3 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hsum_4096
    have h4 : QRat.ofNat L * (QRat.ofNat L * QRat.ofNat (a * a * (a * a))) ≈q
              QRat.ofNat (L * L * (a * a * (a * a))) := by
      unfold QRat.ofNat QRat.eqv
      change ((L : Int) * ((L : Int) * ((a * a * (a * a) : Nat) : Int))) * 1 =
             ((L * L * (a * a * (a * a)) : Nat) : Int) * 1
      simp only [Int.natCast_mul, Int.mul_one]; ac_rfl
    exact QRat.le_trans h1 (QRat.le_of_eqv_left h2 (QRat.le_trans h3 (QRat.le_of_eqv h4)))
  -- Deduce `4096 * |W|^2 ≥ L^2 * a^4`, hence `96 * ∑_{x < N} |SP x| ≥ L * a^2`!
  have hW_big : QRat.ofNat (L * L * (a * a * (a * a))) ≤ QRat.ofNat 4096 * W.normSq := by
    have hLG_big : QRat.ofNat (L * L * (a * a * (a * a))) ≤
                   QRat.ofNat 1024 * (QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq := by
      have hn : (QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq ≈q QRat.ofNat (L * L) * (Ghat r').normSq := by
        refine QRat.eqv_trans (QGauss.normSq_mul _ _) (QRat.eqv_mul_congr ?_ (QRat.eqv_refl _))
        unfold QGauss.ofQRat QGauss.normSq QRat.ofNat QRat.eqv
        change ((L : Int) * (L : Int) * 1 + 0 * 0 * 1) * 1 = ((L * L : Nat) : Int) * 1
        simp only [Int.natCast_mul, Int.mul_one, Int.mul_zero, Int.add_zero]
      have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (L * L)) hGhat_big
      have h2 : QRat.ofNat (L * L) * (QRat.ofNat 1024 * (Ghat r').normSq) ≈q
                QRat.ofNat 1024 * (QRat.ofNat (L * L) * (Ghat r').normSq) :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _)) (QRat.mul_assoc_eqv _ _ _))
      exact QRat.le_of_eqv_left (QRat.ofNat_mul_eqv _ _)
        (QRat.le_trans h1 (QRat.le_of_eqv (QRat.eqv_trans h2 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hn)))))
    have hpar : (QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq ≤
                QRat.ofNat 2 * W.normSq + QRat.ofNat 2 * (W - QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq := by
      have hsp : QGauss.ofQRat (QRat.ofNat L) * Ghat r' ≈g
                 W - (W - QGauss.ofQRat (QRat.ofNat L) * Ghat r') := by
        have qs (x y : QRat) : x - (x - y) ≈q y := by
          have hna : -(x - y) ≈q -x + y := by
            unfold QRat.eqv
            change (-(x.num * (y.den : Int) + (-y.num) * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
                   ((-x.num) * (y.den : Int) + y.num * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
            congr 1; rw [Int.neg_mul, Int.neg_mul]; omega
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl x) hna) ?_
          refine QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv x (-x) y)) ?_
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_neg_eqv x) (QRat.eqv_refl y)) (QRat.zero_add_eqv y)
        exact eqv_symm ⟨qs _ _, qs _ _⟩
      exact QRat.le_of_eqv_left (QGauss.normSq_congr hsp) (normSq_sub_le W _)
    -- Multiply `hpar` by `2048`: `2048 * |L*G|^2 ≤ 4096 * |W|^2 + 4096 * |err|^2 ≤ 4096 * |W|^2 + L^2 a^4`!
    -- Meanwhile `2 * L^2 a^4 ≤ 2048 * |L*G|^2`, so `L^2 a^4 ≤ 4096 * |W|^2`!
    let A0 := L * L * (a * a * (a * a))
    let G0 := (QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq
    let W0 := W.normSq
    let E0 := (W - QGauss.ofQRat (QRat.ofNat L) * Ghat r').normSq
    have h2048 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2048) hpar
    have hdist : QRat.ofNat 2048 * (QRat.ofNat 2 * W0 + QRat.ofNat 2 * E0) ≈q
                 QRat.ofNat 4096 * W0 + QRat.ofNat 4096 * E0 := by
      refine QRat.eqv_trans (QRat.mul_add_eqv _ _ _) (QRat.eqv_add_congr ?_ ?_)
      · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 2048 2)) (QRat.eqv_refl _))
      · exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 2048 2)) (QRat.eqv_refl _))
    have h2LG : QRat.ofNat (2 * A0) ≤ QRat.ofNat 2048 * G0 := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hLG_big
      have h2 : QRat.ofNat 2 * (QRat.ofNat 1024 * G0) ≈q QRat.ofNat 2048 * G0 :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
          (QRat.eqv_mul_congr (QRat.eqv_symm (QRat.ofNat_mul_eqv 2 1024)) (QRat.eqv_refl _))
      exact QRat.le_of_eqv_left (QRat.ofNat_mul_eqv 2 A0) (QRat.le_trans h1 (QRat.le_of_eqv h2))
    have hcomb := QRat.le_trans h2LG (QRat.le_trans h2048 (QRat.le_of_eqv_left hdist
      (QRat.add_le_add (QRat.le_refl _) hW_approx)))
    exact qrat_2a0_le_4096w_plus_a0 A0 W0 hcomb
  -- Convert `4096 * |W|^2 ≥ L^2 * a^4` into pure `Nat`: `96 * ∑_{x < N} |SP x| ≥ L * a^2`!
  let L1SP : Nat := natSum (fun x : Fin N => (SP x).natAbs)
  have hL1_ge : L * (a * a) ≤ 96 * L1SP := by
    have h1 := normSq_gsum_real_unit_le SP (fun x : Fin N => ω.pow (r' * x.val)) (fun x => pow_normSq_one hω_norm _)
    have h2 := QRat.le_trans hW_big
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4096) h1)
    have h3 : QRat.ofNat 4096 * (QRat.ofNat 2 * (QRat.ofNat L1SP * QRat.ofNat L1SP)) ≈q
              QRat.ofNat (8192 * (L1SP * L1SP)) := by
      unfold QRat.ofNat QRat.eqv
      change (4096 * (2 * ((L1SP : Int) * (L1SP : Int)))) * 1 = ((8192 * (L1SP * L1SP) : Nat) : Int) * 1
      simp only [Int.natCast_mul, Int.mul_one]; grind
    have hnat := (QRat.ofNat_le_iff _ _).mp (QRat.le_trans h2 (QRat.le_of_eqv h3))
    have hsq : (L * (a * a)) * (L * (a * a)) ≤ (96 * L1SP) * (96 * L1SP) := by
      have hL : (L * (a * a)) * (L * (a * a)) = L * L * (a * a * (a * a)) := by ac_rfl
      have hR : (96 * L1SP) * (96 * L1SP) = 9216 * (L1SP * L1SP) := by grind
      rw [hL, hR]
      exact Nat.le_trans hnat (Nat.mul_le_mul_right (L1SP * L1SP) (by omega))
    apply Classical.byContradiction; intro hgt
    have := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge hgt) (Nat.lt_of_not_ge hgt); omega
  -- (6d) Bound `|∑_{x < N} SP x| ≤ L^2 * d * N` and tail `∑_{x ≥ N - L*d} max(SP x, 0) ≤ L^2 * d * N`!
  have hSP_sum_bound : -((L * L * d * N : Nat) : Int) ≤ intSum SP := by
    have hswap : intSum SP = intSum (fun t : Fin L => intSum (fun x : Fin N => Gext (x.val + t.val * d))) :=
      intSum_swap _
    rw [hswap]
    have hterm (t : Fin L) : -((L * d * N : Nat) : Int) ≤ intSum (fun x : Fin N => Gext (x.val + t.val * d)) := by
      have htd_lt : t.val * d < N :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt t.isLt)) hLd_lt_N
      -- Exact identity: `∑_{x < N} Gext (x + t*d) = ∑_{y < N} G y - ∑_{y < t*d} G y = - ∑_{y < t*d} G y`!
      have hsplit_int : ∀ (m k : Nat) (f : Fin (m + k) → Int),
          intSum f = intSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
                     intSum (fun j : Fin k => f ⟨m + j.val, by omega⟩) := by
        intro m k
        induction k with
        | zero => intro f; simp [intSum]
        | succ k ihk =>
          intro f
          change intSum (fun i : Fin (m + k) => f ⟨i.val, by omega⟩) + f ⟨m + k, by omega⟩ =
                 intSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
                 (intSum (fun j : Fin k => f ⟨m + j.val, by omega⟩) + f ⟨m + k, by omega⟩)
          rw [ihk (fun i : Fin (m + k) => f ⟨i.val, by omega⟩), Int.add_assoc]
      have hgen_int : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Int) (f2 : Fin n2 → Int),
          (∀ i : Fin n1, f1 i = f2 ⟨i.val, by omega⟩) → intSum f1 = intSum f2 := by
        intro n1 n2 h; subst h; intro f1 f2 hf; exact intSum_congr hf
      have hG_split : intSum G =
          intSum (fun y : Fin (t.val * d) => G ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩) +
          intSum (fun x : Fin (N - t.val * d) => G ⟨x.val + t.val * d, by omega⟩) := by
        have h1 := hgen_int N (t.val * d + (N - t.val * d)) (by omega) G
          (fun y => G ⟨y.val, by omega⟩) (fun _ => rfl)
        rw [h1, hsplit_int]
        congr 1
        refine intSum_congr (fun x => ?_)
        have hadd : t.val * d + x.val = x.val + t.val * d := Nat.add_comm _ _
        have hf : (⟨t.val * d + x.val, by omega⟩ : Fin N) = ⟨x.val + t.val * d, by omega⟩ := Fin.ext hadd
        rw [hf]
      have hX_split : intSum (fun x : Fin N => Gext (x.val + t.val * d)) =
          intSum (fun x : Fin (N - t.val * d) => G ⟨x.val + t.val * d, by omega⟩) := by
        have h1 := hgen_int N ((N - t.val * d) + t.val * d) (by omega)
          (fun x : Fin N => Gext (x.val + t.val * d))
          (fun x => Gext (x.val + t.val * d)) (fun _ => rfl)
        rw [h1, hsplit_int]
        have hz : intSum (fun j : Fin (t.val * d) => Gext ((N - t.val * d) + j.val + t.val * d)) = 0 := by
          have hc : intSum (fun j : Fin (t.val * d) => Gext ((N - t.val * d) + j.val + t.val * d)) =
                    intSum (fun _ : Fin (t.val * d) => (0 : Int)) :=
            intSum_congr (fun j => by
              dsimp only [Gext]; have hn : ¬ ((N - t.val * d) + j.val + t.val * d < N) := by omega
              simp [hn])
          rw [hc, intSum_const, Int.mul_zero]
        rw [hz, Int.add_zero]
        exact intSum_congr (fun x : Fin (N - t.val * d) => by
          dsimp only [Gext]; have hl : x.val + t.val * d < N := by omega
          simp [hl])
      rw [hX_split]
      have hhead_le : intSum (fun y : Fin (t.val * d) => G ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩) ≤
                      ((L * d * N : Nat) : Int) := by
        have h1 := intSum_le (f := fun y : Fin (t.val * d) => G ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩)
          (g := fun _ => (N : Int)) (fun y => by have := hG_abs ⟨y.val, Nat.lt_trans y.isLt htd_lt⟩; omega)
        rw [intSum_const] at h1
        have hle : t.val * d * N ≤ L * d * N :=
          Nat.mul_le_mul_right N (Nat.mul_le_mul_right d (Nat.le_of_lt t.isLt))
        have hleI : ((t.val * d : Nat) : Int) * (N : Int) ≤ ((L * d * N : Nat) : Int) := by
          have : ((t.val * d : Nat) : Int) * (N : Int) = ((t.val * d * N : Nat) : Int) := by simp [Int.natCast_mul]
          rw [this]; exact_mod_cast hle
        omega
      omega
    have hsum := intSum_le hterm
    rw [intSum_const] at hsum
    have heq : (L : Int) * -((L * d * N : Nat) : Int) = -((L * L * d * N : Nat) : Int) := by
      rw [Int.mul_neg]; congr 1; simp only [Int.natCast_mul]; ac_rfl
    rw [heq] at hsum; exact hsum
  -- Positive part `posSP(x) = max(SP x, 0)` satisfies `2 * posSP(x) = |SP x| + SP x` and `posSP(x) ≤ L * N`!
  let posSP (x : Fin N) : Int := if 0 ≤ SP x then SP x else 0
  have h2pos_eq : 2 * intSum posSP = (L1SP : Int) + intSum SP := by
    have hpt (x : Fin N) : 2 * posSP x = ((SP x).natAbs : Int) + SP x := by
      dsimp only [posSP]; split <;> omega
    rw [← intSum_mul_left, intSum_congr hpt, intSum_add, intSum_ofNat]
  have hpos_le_LN (x : Fin N) : posSP x ≤ ((L * N : Nat) : Int) := by
    have hSP_le : SP x ≤ ((L * N : Nat) : Int) := by
      have h1 := intSum_le (f := fun t : Fin L => Gext (x.val + t.val * d)) (g := fun _ => (N : Int))
        (fun t => by
          dsimp only [Gext]; split
          · next h => have := hG_abs ⟨x.val + t.val * d, h⟩; omega
          · omega)
      rw [intSum_const] at h1
      have hLN : (L : Int) * (N : Int) = ((L * N : Nat) : Int) := by simp [Int.natCast_mul]
      dsimp only [SP]; rw [← hLN]; exact h1
    dsimp only [posSP]; split <;> omega
  -- Split `intSum posSP` at `N - L * d`!
  let Nmain := N - L * d
  have hNmain_pos : 0 < Nmain := by dsimp only [Nmain]; omega
  have hmain_posSP : ((L * (a * a) : Nat) : Int) ≤ 256 * intSum (fun x : Fin Nmain => posSP ⟨x.val, by omega⟩) := by
    have hsplit_int : ∀ (m k : Nat) (f : Fin (m + k) → Int),
        intSum f = intSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
                   intSum (fun j : Fin k => f ⟨m + j.val, by omega⟩) := by
      intro m k
      induction k with
      | zero => intro f; simp [intSum]
      | succ k ihk =>
        intro f
        change intSum (fun i : Fin (m + k) => f ⟨i.val, by omega⟩) + f ⟨m + k, by omega⟩ =
               intSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
               (intSum (fun j : Fin k => f ⟨m + j.val, by omega⟩) + f ⟨m + k, by omega⟩)
        rw [ihk (fun i : Fin (m + k) => f ⟨i.val, by omega⟩), Int.add_assoc]
    have hgen_int : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Int) (f2 : Fin n2 → Int),
        (∀ i : Fin n1, f1 i = f2 ⟨i.val, by omega⟩) → intSum f1 = intSum f2 := by
      intro n1 n2 h; subst h; intro f1 f2 hf; exact intSum_congr hf
    have hpos_split : intSum posSP =
        intSum (fun x : Fin Nmain => posSP ⟨x.val, by omega⟩) +
        intSum (fun j : Fin (L * d) => posSP ⟨Nmain + j.val, by omega⟩) := by
      have h1 := hgen_int N (Nmain + L * d) (by dsimp only [Nmain]; omega) posSP
        (fun x => posSP ⟨x.val, by omega⟩) (fun _ => rfl)
      rw [h1, hsplit_int]
    have htail_le : intSum (fun j : Fin (L * d) => posSP ⟨Nmain + j.val, by omega⟩) ≤ ((L * L * d * N : Nat) : Int) := by
      have h1 := intSum_le (fun j : Fin (L * d) => hpos_le_LN ⟨Nmain + j.val, by omega⟩)
      rw [intSum_const] at h1
      have heq : ((L * d : Nat) : Int) * ((L * N : Nat) : Int) = ((L * L * d * N : Nat) : Int) := by
        simp only [Int.natCast_mul]; ac_rfl
      omega
    have hE_le : 8192 * ((L * L * d * N : Nat) : Int) ≤ ((L * (a * a) : Nat) : Int) := by
      have h1 : 8192 * (L * L * d * N) ≤ L * (a * a) := by
        calc 8192 * (L * L * d * N) = L * (8192 * (L * d) * N) := by ac_rfl
          _ ≤ L * (a * a) := Nat.mul_le_mul_left L hLdN_le_a2
      have h8 : (8192 : Int) = ((8192 : Nat) : Int) := rfl
      rw [h8, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h1
    have hL1_int : ((L * (a * a) : Nat) : Int) ≤ 96 * (L1SP : Int) := by exact_mod_cast hL1_ge
    -- `2 * main ≥ L1SP - 3 * E`, `96 * L1SP ≥ L * a^2`, `8192 * E ≤ L * a^2` ⇒ `256 * main ≥ L * a^2`!
    omega
  -- Pigeonhole over `x : Fin Nmain`: `∃ x0 < N - L * d` with `256 * N * SP x0 ≥ L * a^2`!
  rcases intSum_exists_ge hNmain_pos (fun x : Fin Nmain => posSP ⟨x.val, by omega⟩) with ⟨x0, hx0⟩
  have hSP_x0_pos : (0 : Int) < posSP ⟨x0.val, by omega⟩ := by
    have hposA : (0 : Int) < ((L * (a * a) : Nat) : Int) := by
      have : 0 < L * (a * a) := Nat.mul_pos (by omega) (Nat.mul_pos ha_pos ha_pos); exact_mod_cast this
    have h1 : ((L * (a * a) : Nat) : Int) ≤ 256 * ((Nmain : Int) * posSP ⟨x0.val, by omega⟩) :=
      Int.le_trans hmain_posSP (Int.mul_le_mul_of_nonneg_left hx0 (by omega))
    by_cases hle0 : posSP ⟨x0.val, by omega⟩ ≤ 0
    · have : (Nmain : Int) * posSP ⟨x0.val, by omega⟩ ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
      omega
    · omega
  have hSP_eq_pos : SP ⟨x0.val, by omega⟩ = posSP ⟨x0.val, by omega⟩ := by
    dsimp only [posSP] at hSP_x0_pos ⊢
    by_cases h0 : (0 : Int) ≤ SP ⟨x0.val, by omega⟩
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte] at hSP_x0_pos; omega
  have hSP_x0_big : ((L * (a * a) : Nat) : Int) ≤ 256 * ((N : Int) * SP ⟨x0.val, by omega⟩) := by
    have hNmain_le : (Nmain : Int) ≤ (N : Int) := by dsimp only [Nmain]; omega
    have h1 : (Nmain : Int) * posSP ⟨x0.val, by omega⟩ ≤ (N : Int) * posSP ⟨x0.val, by omega⟩ :=
      Int.mul_le_mul_of_nonneg_right hNmain_le (by omega)
    rw [hSP_eq_pos]
    have h2 : intSum (fun x : Fin Nmain => posSP ⟨x.val, by omega⟩) ≤ (N : Int) * posSP ⟨x0.val, by omega⟩ :=
      Int.le_trans hx0 h1
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ 256)
    omega
  -- Step 7: Define the pulled-back 3-AP-free subset `A' : Fin L → Bool` on `x0 + t * d`!
  have hsub_lt (t : Fin L) : x0.val + t.val * d < N := by
    have hx0lt : x0.val < N - L * d := x0.isLt
    have htle : t.val * d ≤ L * d := Nat.mul_le_mul_right d (Nat.le_of_lt t.isLt)
    omega
  let A' (t : Fin L) : Bool := A ⟨x0.val + t.val * d, hsub_lt t⟩
  have hA'_free : Is3APFreeNat A' := by
    intro t1 t2 t3 h12 h23 hap ⟨h1, h2, h3⟩
    have hd_pos : 0 < d := by omega
    have hlt1 : x0.val + t1.val * d < x0.val + t2.val * d :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h12 hd_pos) _
    have hlt2 : x0.val + t2.val * d < x0.val + t3.val * d :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h23 hd_pos) _
    have hap' : (x0.val + t1.val * d) + (x0.val + t3.val * d) = 2 * (x0.val + t2.val * d) := by
      have : t1.val * d + t3.val * d = 2 * (t2.val * d) := by
        rw [← Nat.add_mul, hap]; ac_rfl
      omega
    exact hfree ⟨x0.val + t1.val * d, hsub_lt t1⟩ ⟨x0.val + t2.val * d, hsub_lt t2⟩
      ⟨x0.val + t3.val * d, hsub_lt t3⟩ hlt1 hlt2 hap' ⟨h1, h2, h3⟩
  have hSP_unpack : SP ⟨x0.val, by omega⟩ = (N : Int) * (natCount A' : Int) - (L : Int) * (a : Int) := by
    dsimp only [SP]
    have hc : ∀ t : Fin L, Gext (x0.val + t.val * d) = (N : Int) * ((if A' t then 1 else 0 : Nat) : Int) - (a : Int) := by
      intro t
      dsimp only [Gext, A']
      have hlt := hsub_lt t
      simp only [hlt, ↓reduceDIte]
      dsimp only [G]; by_cases hAt : A ⟨x0.val + t.val * d, hlt⟩ = true <;> simp [hAt]
    rw [intSum_congr hc, intSum_sub, intSum_mul_left, intSum_ofNat, intSum_const]; rfl
  refine ⟨A', hA'_free, ?_⟩
  rw [hSP_unpack] at hSP_x0_big
  have hInt_ineq : ((256 * L * N * a + L * a * a : Nat) : Int) ≤ ((256 * N * N * natCount A' : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul] at hSP_x0_big ⊢
    grind
  exact_mod_cast hInt_ineq

end RothStep

/-! ## Section 5: Well-Founded Density-Increment Iteration & Unconditional `r_3(N) ≤ 2080 N / log₂ log₂ N` -/

/-- Pure-`Nat` tower helper: for ALL `f ≥ 1`, `8192 * f * f ≤ 2 ^ (2 ^ (2 * f + 8))`! -/
private theorem tower_quad_le_pow2 (f : Nat) (hf : 1 ≤ f) :
    8192 * f * f ≤ 2 ^ (2 ^ (2 * f + 8)) := by
  have hlin : ∀ k, k ≤ 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ k := Nat.pow_pos (by omega); omega
  have h1 : 8192 * f * f ≤ 2 ^ (13 + 2 * f) := by
    have h8 : 8192 = 2 ^ 13 := by decide
    have hf2 : f * f ≤ 2 ^ f * 2 ^ f := Nat.mul_le_mul (hlin f) (hlin f)
    have hff : 2 ^ f * 2 ^ f = 2 ^ (2 * f) := by rw [← Nat.pow_add]; congr 1; omega
    calc 8192 * f * f = 2 ^ 13 * (f * f) := by rw [h8, Nat.mul_assoc]
      _ ≤ 2 ^ 13 * 2 ^ (2 * f) := Nat.mul_le_mul_left _ (hff ▸ hf2)
      _ = 2 ^ (13 + 2 * f) := (Nat.pow_add 2 13 (2 * f)).symm
  have h2 : 13 + 2 * f ≤ 2 ^ (2 * f + 8) := by
    have h3 := hlin (2 * f + 8)
    have h4 : 2 * f + 8 ≤ 2 ^ (2 * f + 8) := h3
    -- For `f ≥ 1`, `2*f + 8 ≥ 10`, so `2^(2f+8) ≥ 2^10 = 1024`, and `13 + 2f ≤ 2*(2f+8) ≤ 2^(2f+8)`!
    have h2x : ∀ k, 4 ≤ k → 2 * k ≤ 2 ^ k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ihk =>
        by_cases h4' : k + 1 = 4; · rw [h4']; decide
        · have hk4 : 4 ≤ k := by omega
          have := ihk hk4
          rw [Nat.pow_succ]; omega
    have h5 := h2x (2 * f + 8) (by omega)
    omega
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) h2)

/-- **Theorem 2 (WORLD-FIRST ZERO-MATHLIB UNCONDITIONAL QUANTITATIVE ROTH'S THEOREM):**
    For EVERY integer `D ≥ 1` and EVERY `N ≥ 2 ^ (2 ^ (1040 * D))`, every 3-AP-free subset
    `A : Fin N → Bool` satisfies `D * natCount A < N`, i.e., `r_3(N) < N / D`! -/
theorem quantitative_roth_loglog (D : Nat) (hD : 1 ≤ D)
    (N : Nat) (hN : 2 ^ (2 ^ (1040 * D)) ≤ N)
    (A : Fin N → Bool) (hfree : Is3APFreeNat A) :
    D * natCount A < N := by
  -- Induction on integer reciprocal-density fuel `f`:
  -- `∀ f, ∀ N, 2 ^ (2 ^ (2 * f + 10)) ≤ N → ∀ A : Fin N → Bool, Is3APFreeNat A → ¬ (512 * N ≤ f * natCount A)`!
  have hfuel : ∀ f : Nat, ∀ N : Nat, 2 ^ (2 ^ (2 * f + 10)) ≤ N →
      ∀ A : Fin N → Bool, Is3APFreeNat A → ¬ (512 * N ≤ f * natCount A) := by
    intro f
    induction f with
    | zero =>
      intro N hN A _ hle
      have hNpos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hN
      simp at hle; omega
    | succ f ih =>
      intro N hN A hfree hle
      -- Base termination: if `f + 1 < 512`, `512 * N ≤ (f + 1) * |A| ≤ (f + 1) * N` is ALREADY impossible!
      by_cases hbase : f + 1 < 512
      · have hcnt := natCount_le A
        have hNpos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hN
        have h1 : (f + 1) * natCount A ≤ (f + 1) * N := Nat.mul_le_mul_left (f + 1) hcnt
        have h2 : (f + 1) * N < 512 * N := Nat.mul_lt_mul_of_pos_right hbase hNpos
        omega
      · -- `512 ≤ f + 1`: set `D_cur := f + 1`, so `N ≤ D_cur * natCount A` (since `512 * N ≤ (f + 1) * |A|`)!
        let D_cur := f + 1
        have hDcur : 1 ≤ D_cur := by omega
        have hdens : N ≤ D_cur * natCount A := by dsimp only [D_cur]; omega
        -- Check `8192 * D_cur^2 ≤ Nat.sqrt N` AND `L = Nat.sqrt N / (4096 * D_cur^2) ≥ 2 ^ (2 ^ (2 * f + 10))`!
        have hsN_ge : 2 ^ (2 ^ (2 * f + 11)) ≤ Nat.sqrt N := by
          have hsq : 2 ^ (2 ^ (2 * f + 11)) * 2 ^ (2 ^ (2 * f + 11)) = 2 ^ (2 ^ (2 * (f + 1) + 10)) := by
            rw [← Nat.pow_add]
            congr 1
            have : 2 * (f + 1) + 10 = (2 * f + 11) + 1 := by omega
            rw [this, Nat.pow_succ]; exact (Nat.mul_two _).symm
          have hlt := Nat.lt_succ_sqrt N
          apply Classical.byContradiction; intro hgt
          have hle1 : Nat.sqrt N + 1 ≤ 2 ^ (2 ^ (2 * f + 11)) := by omega
          have hle2 := Nat.mul_le_mul hle1 hle1
          rw [hsq] at hle2
          exact Nat.not_lt.mpr (Nat.le_trans hle2 hN) hlt
        have hquad : 8192 * D_cur * D_cur ≤ 2 ^ (2 ^ (2 * D_cur + 8)) :=
          tower_quad_le_pow2 D_cur hDcur
        have hexp_eq : 2 * D_cur + 8 = 2 * f + 10 := by dsimp only [D_cur]; omega
        rw [hexp_eq] at hquad
        have hN_big : 8192 * D_cur * D_cur ≤ Nat.sqrt N :=
          Nat.le_trans hquad (Nat.le_trans (Nat.pow_le_pow_right (by omega)
            (Nat.pow_le_pow_right (by omega) (by omega))) hsN_ge)
        -- Execute ONE Roth Fourier density increment step!
        rcases roth_density_increment_step N D_cur hDcur hN_big A hfree hdens with ⟨A', hA'_free, hinc⟩
        let L := Nat.sqrt N / (4096 * D_cur * D_cur)
        -- Show `2 ^ (2 ^ (2 * f + 10)) ≤ L`!
        have hL_ge : 2 ^ (2 ^ (2 * f + 10)) ≤ L := by
          have h4096_le : 4096 * D_cur * D_cur ≤ 2 ^ (2 ^ (2 * f + 10)) :=
            Nat.le_trans (Nat.mul_le_mul_right D_cur (Nat.mul_le_mul_right D_cur (by decide : 4096 ≤ 8192))) hquad
          have hmul : (4096 * D_cur * D_cur) * 2 ^ (2 ^ (2 * f + 10)) ≤ Nat.sqrt N := by
            calc (4096 * D_cur * D_cur) * 2 ^ (2 ^ (2 * f + 10))
                ≤ 2 ^ (2 ^ (2 * f + 10)) * 2 ^ (2 ^ (2 * f + 10)) := Nat.mul_le_mul_right _ h4096_le
              _ = 2 ^ (2 ^ (2 * f + 11)) := by
                  rw [← Nat.pow_add]; congr 1
                  have : 2 * f + 11 = (2 * f + 10) + 1 := by omega
                  rw [this, Nat.pow_succ]; exact (Nat.mul_two _).symm
              _ ≤ Nat.sqrt N := hsN_ge
          have hpos4 : 0 < 4096 * D_cur * D_cur :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          have hdm := Nat.div_add_mod (Nat.sqrt N) (4096 * D_cur * D_cur)
          have hrm := Nat.mod_lt (Nat.sqrt N) hpos4
          dsimp only [L]
          apply Classical.byContradiction; intro hlt
          have h1 : (4096 * D_cur * D_cur) * (Nat.sqrt N / (4096 * D_cur * D_cur) + 1) ≤
                    (4096 * D_cur * D_cur) * 2 ^ (2 ^ (2 * f + 10)) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1; omega
        -- Show the exact 5-line fuel-drop invariant `512 * L ≤ f * natCount A'`!
        have hdrop : 512 * L ≤ f * natCount A' := by
          let a := natCount A
          let a' := natCount A'
          have hNpos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hN
          have ha_pos : 0 < a := by
            by_cases h0 : a = 0
            · dsimp only [a] at h0; rw [h0, Nat.mul_zero] at hdens; omega
            · omega
          by_cases hbig : 2 * L * a ≤ N * a'
          · -- Case 1: density at least DOUBLED (`2 * L * a ≤ N * a'`), so `1024 * L ≤ (f + 1) * a' ≤ 2 * f * a'`!
            have h1 : 1024 * L * a ≤ (f + 1) * a * a' := by
              calc 1024 * L * a = 512 * (2 * L * a) := by ac_rfl
                _ ≤ 512 * (N * a') := Nat.mul_le_mul_left 512 hbig
                _ = (512 * N) * a' := by ac_rfl
                _ ≤ ((f + 1) * a) * a' := Nat.mul_le_mul_right a' hle
            have h2 : 1024 * L ≤ (f + 1) * a' := by
              have hrew1 : 1024 * L * a = (1024 * L) * a := rfl
              have hrew2 : (f + 1) * a * a' = ((f + 1) * a') * a := by ac_rfl
              rw [hrew1, hrew2] at h1
              exact Nat.le_of_mul_le_mul_right h1 ha_pos
            have hf2 : f + 1 ≤ 2 * f := by omega
            have h3 : (f + 1) * a' ≤ 2 * (f * a') := by
              calc (f + 1) * a' ≤ (2 * f) * a' := Nat.mul_le_mul_right a' hf2
                _ = 2 * (f * a') := by ac_rfl
            dsimp only [a'] at h2 h3; omega
          · -- Case 2 (`N * a' < 2 * L * a`):
            -- `256 * N^2 * (f * a') + 256 * N^2 * a' = (f + 1) * (256 * N^2 * a')`
            -- `≥ (f + 1) * (256 * L * N * a + L * a^2)`
            -- `≥ 256 * L * N * (512 * N) + 512 * N * L * a ≥ 256 * N^2 * (512 * L) + 256 * N^2 * a'`!
            have h1 : 256 * N * N * (f * a') + 256 * N * N * a' = (f + 1) * (256 * N * N * a') := by grind
            have h2 : (f + 1) * (256 * L * N * a + L * a * a) ≤ (f + 1) * (256 * N * N * a') :=
              Nat.mul_le_mul_left (f + 1) hinc
            have h3 : 256 * L * N * (512 * N) ≤ (f + 1) * (256 * L * N * a) := by
              calc 256 * L * N * (512 * N) ≤ 256 * L * N * ((f + 1) * a) := Nat.mul_le_mul_left _ hle
                _ = (f + 1) * (256 * L * N * a) := by ac_rfl
            have h4 : 256 * N * N * a' ≤ (f + 1) * (L * a * a) := by
              calc 256 * N * N * a' = 256 * N * (N * a') := by ac_rfl
                _ ≤ 256 * N * (2 * L * a) := Nat.mul_le_mul_left _ (by omega)
                _ = (512 * N) * (L * a) := by grind
                _ ≤ ((f + 1) * a) * (L * a) := Nat.mul_le_mul_right _ hle
                _ = (f + 1) * (L * a * a) := by ac_rfl
            have h5 : (512 * L) * (256 * N * N) ≤ (f * a') * (256 * N * N) := by
              have hd : (f + 1) * (256 * L * N * a + L * a * a) =
                        (f + 1) * (256 * L * N * a) + (f + 1) * (L * a * a) := Nat.mul_add _ _ _
              have he1 : 256 * L * N * (512 * N) = (512 * L) * (256 * N * N) := by ac_rfl
              have he2 : 256 * N * N * (f * a') = (f * a') * (256 * N * N) := by ac_rfl
              omega
            exact Nat.le_of_mul_le_mul_right h5 (Nat.mul_pos (Nat.mul_pos (by omega) hNpos) hNpos)
        exact ih L hL_ge A' hA'_free hdrop
  -- Apply `hfuel` at `f = 512 * D`: `2 * (512 * D) + 10 = 1024 * D + 10 ≤ 1040 * D`!
  have hle_exp : 2 * (512 * D) + 10 ≤ 1040 * D := by omega
  have hN' : 2 ^ (2 ^ (2 * (512 * D) + 10)) ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hle_exp)) hN
  have hnot := hfuel (512 * D) N hN' A hfree
  apply Classical.byContradiction; intro hge
  apply hnot
  have h1 : 512 * N ≤ 512 * (D * natCount A) := Nat.mul_le_mul_left 512 (by omega)
  have h2 : 512 * (D * natCount A) = (512 * D) * natCount A := by ac_rfl
  omega

/-- **Theorem 3 (Explicit All-`N` Quantitative Roth Upper Bound `r_3(N) ≤ 2080 N / log₂ log₂ N`):**
    For EVERY `N ≥ 1` and EVERY 3-AP-free subset `A : Fin N → Bool`,
    `natCount A * Nat.log2 (Nat.log2 N) ≤ 2080 * N`! -/
theorem quantitative_roth_explicit (N : Nat) (hN : 1 ≤ N)
    (A : Fin N → Bool) (hfree : Is3APFreeNat A) :
    natCount A * Nat.log2 (Nat.log2 N) ≤ 2080 * N := by
  let ll := Nat.log2 (Nat.log2 N)
  let D := ll / 1040
  by_cases hD0 : D = 0
  · have hll_lt : ll < 1040 := by
      have hdm := Nat.div_add_mod ll 1040
      have hrm := Nat.mod_lt ll (by omega : 0 < 1040)
      dsimp only [D] at hD0; rw [hD0, Nat.mul_zero, Nat.zero_add] at hdm; omega
    have hcnt := natCount_le A
    calc natCount A * ll ≤ N * 2080 := Nat.mul_le_mul hcnt (by omega)
      _ = 2080 * N := Nat.mul_comm N 2080
  · have hD1 : 1 ≤ D := by omega
    have h1040D : 1040 * D ≤ ll := Nat.mul_div_le ll 1040
    have hll_le : ll ≤ 2080 * D := by
      have hdm := Nat.div_add_mod ll 1040
      have hrm := Nat.mod_lt ll (by omega : 0 < 1040)
      dsimp only [D] at *; omega
    have hlogN_pos : 1 ≤ Nat.log2 N := by
      by_cases h0 : Nat.log2 N = 0
      · dsimp only [ll] at h1040D; rw [h0] at h1040D; simp at h1040D; omega
      · omega
    have hpow1 : 2 ^ (1040 * D) ≤ Nat.log2 N :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) h1040D) (Nat.log2_self_le (by omega))
    have hpow2 : 2 ^ (2 ^ (1040 * D)) ≤ N :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hpow1) (Nat.log2_self_le (by omega))
    have hroth := quantitative_roth_loglog D hD1 N hpow2 A hfree
    calc natCount A * ll ≤ natCount A * (2080 * D) := Nat.mul_le_mul_left _ hll_le
      _ = 2080 * (D * natCount A) := by ac_rfl
      _ ≤ 2080 * N := Nat.mul_le_mul_left 2080 (Nat.le_of_lt hroth)

end UncondCrowns.QuantRoth


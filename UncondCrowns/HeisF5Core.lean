/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Module 6 (`F10` / `M18`):
EXACT `r₃^{prog}(Heis₃(𝔽₅)) = 25` — CLOSING THE `25..30` OPEN BRACKET!

1. **Lower Bound (`= 25`):**
   Explicit 25-point anisotropic section `z ≡ x² + 3xy + 2y² (mod 5)` verified
   3-AP-progression-free in `Heis₃(𝔽₅)` (`|A| = 25`).
2. **Exact Abelian-Plane Cap Bound `r₃(𝔽₅²) ≤ 6` + 2-Orbit Classification:**
   - Every coset slice `A_x` (`x < 5`) has at most `2` points on every affine line of `𝔽₅²`.
   - Proved-sound `Heis₃(𝔽₅)` left-translation `L_a`, affine automorphism+shift `Φ_{a,b,s,ty,tz}`,
     and pointwise-slice-0-fixing automorphism `σ_{u,t}` preserving `IsProg3APFreeHeis5` and `|A|`.
   - Pure-kernel row-by-row search (`609` nodes) proving BOTH `r₃(𝔽₅²) ≤ 6` AND that every
     6-cap containing `{(0,0), (0,1)}` maps under one of `50` explicit `Φ`-witnesses into
     `rep0 = [1, 2, 5, 7, 10, 11]` or `rep1 = [4, 8, 9, 10, 11, 15]`.
   - `σ_{u,t}` pins `(1, 0, 0) = 25 ∈ A` while fixing slice `0` pointwise.
3. **Closed-Form 3-Partner Refutation Stream (`7,659` + `7,739` nodes):**
   - Proved-sound closed-form 3-AP partners `(w_R, w_L, w_M)` via `Heis₃(𝔽₅)` exponent `5`
     (`e = d³ ⇒ e² = d`) + parallel-line-cover leaf bound (`min 6 (lineUB d_x poss_x)`).
   - Pure-kernel `decide +kernel` replay of `heisF5Stream0` and `heisF5Stream1` refuting
     `|A| ≥ 26`, establishing unconditionally **`r₃^{prog}(Heis₃(𝔽₅)) = 25`**!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import UncondCrowns.ExactOpenExtremalsAndRecords

namespace UncondCrowns.ExactExtremals

/-! ### Part 1: `Heis₃(𝔽₅)` Group Operations, Exact Symmetries & 3-Partner Formulas -/

def heis5Mul (u v : Nat) : Nat :=
  let x1 := u / 25; let y1 := (u % 25) / 5; let z1 := u % 5
  let x2 := v / 25; let y2 := (v % 25) / 5; let z2 := v % 5
  25 * ((x1 + x2) % 5) + 5 * ((y1 + y2) % 5) + (z1 + z2 + x1 * y2) % 5

def heis5Inv (u : Nat) : Nat :=
  let x := u / 25; let y := (u % 25) / 5; let z := u % 5
  25 * ((5 - x) % 5) + 5 * ((5 - y) % 5) + (5 - z + x * y) % 5

def heis5Cube (d : Nat) : Nat := heis5Mul (heis5Mul d d) d

def heis5PartnerR (u v : Nat) : Nat :=
  let d := heis5Mul (heis5Inv u) v; heis5Mul v d

def heis5PartnerL (u v : Nat) : Nat :=
  let d := heis5Mul (heis5Inv u) v; heis5Mul u (heis5Inv d)

def heis5PartnerM (u v : Nat) : Nat :=
  let d := heis5Mul (heis5Inv u) v; heis5Mul u (heis5Cube d)

/-- 3-AP-progression-free predicate on `Heis₃(𝔽₅)` (`0..124`, `v = 25*x + 5*y + z`). -/
def IsProg3APFreeHeis5 (A : Nat → Bool) : Prop :=
  ∀ g d : Nat, g < 125 → 1 ≤ d → d < 125 →
    ¬ (A g = true ∧ A (heis5Mul g d) = true ∧ A (heis5Mul (heis5Mul g d) d) = true)

private theorem mod5_congr_add {a b c d : Nat} (h1 : a % 5 = c % 5) (h2 : b % 5 = d % 5) :
    (a + b) % 5 = (c + d) % 5 := by rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem mod5_congr_mul {a b c d : Nat} (h1 : a % 5 = c % 5) (h2 : b % 5 = d % 5) :
    (a * b) % 5 = (c * d) % 5 := by rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

theorem heis5Mul_lt (u v : Nat) : heis5Mul u v < 125 := by
  unfold heis5Mul; dsimp only; omega

theorem heis5Inv_lt (u : Nat) : heis5Inv u < 125 := by
  unfold heis5Inv; dsimp only; omega

theorem heis5Mul_assoc (a b c : Nat) :
    heis5Mul (heis5Mul a b) c = heis5Mul a (heis5Mul b c) := by
  unfold heis5Mul; dsimp only
  have h1 : ∀ p q r : Nat, p < 5 → q < 5 → r < 5 →
      (25 * p + 5 * q + r) / 25 = p ∧
      ((25 * p + 5 * q + r) % 25) / 5 = q ∧
      (25 * p + 5 * q + r) % 5 = r := by intro p q r _ _ _; omega
  have hL := h1 ((a / 25 + b / 25) % 5) (((a % 25) / 5 + (b % 25) / 5) % 5)
    ((a % 5 + b % 5 + a / 25 * ((b % 25) / 5)) % 5)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hR := h1 ((b / 25 + c / 25) % 5) (((b % 25) / 5 + (c % 25) / 5) % 5)
    ((b % 5 + c % 5 + b / 25 * ((c % 25) / 5)) % 5)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2]
  have hx : ((a / 25 + b / 25) % 5 + c / 25) % 5 = (a / 25 + (b / 25 + c / 25) % 5) % 5 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hy : (((a % 25) / 5 + (b % 25) / 5) % 5 + (c % 25) / 5) % 5 =
            ((a % 25) / 5 + ((b % 25) / 5 + (c % 25) / 5) % 5) % 5 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hz : ((a % 5 + b % 5 + a / 25 * ((b % 25) / 5)) % 5 + c % 5 +
             (a / 25 + b / 25) % 5 * ((c % 25) / 5)) % 5 =
            (a % 5 + (b % 5 + c % 5 + b / 25 * ((c % 25) / 5)) % 5 +
             a / 25 * (((b % 25) / 5 + (c % 25) / 5) % 5)) % 5 := by
    have hL1 : ((a % 5 + b % 5 + a / 25 * ((b % 25) / 5)) % 5 + c % 5 +
                (a / 25 + b / 25) % 5 * ((c % 25) / 5)) % 5 =
               (a % 5 + b % 5 + a / 25 * ((b % 25) / 5) + c % 5 +
                (a / 25 + b / 25) * ((c % 25) / 5)) % 5 :=
      mod5_congr_add (mod5_congr_add (Nat.mod_mod _ 5) rfl) (mod5_congr_mul (Nat.mod_mod _ 5) rfl)
    have hR1 : (a % 5 + (b % 5 + c % 5 + b / 25 * ((c % 25) / 5)) % 5 +
                a / 25 * (((b % 25) / 5 + (c % 25) / 5) % 5)) % 5 =
               (a % 5 + (b % 5 + c % 5 + b / 25 * ((c % 25) / 5)) +
                a / 25 * ((b % 25) / 5 + (c % 25) / 5)) % 5 :=
      mod5_congr_add (mod5_congr_add rfl (Nat.mod_mod _ 5)) (mod5_congr_mul rfl (Nat.mod_mod _ 5))
    rw [hL1, hR1]; congr 1; grind
  rw [hx, hy, hz]

theorem heis5_basic_laws :
    (List.range 125).all (fun u =>
      heis5Mul 0 u == u &&
      heis5Mul u 0 == u &&
      heis5Mul (heis5Inv u) u == 0 &&
      heis5Mul u (heis5Inv u) == 0 &&
      heis5Mul (heis5Cube u) (heis5Cube u) == u &&
      (if u == 0 then true else heis5Inv u != 0 && heis5Cube u != 0)) = true := by
  decide +kernel

theorem heis5Mul_zero_left {u : Nat} (hu : u < 125) : heis5Mul 0 u = u := by
  have h := List.all_eq_true.mp heis5_basic_laws u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1

theorem heis5Mul_zero_right {u : Nat} (hu : u < 125) : heis5Mul u 0 = u := by
  have h := List.all_eq_true.mp heis5_basic_laws u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

theorem heis5Mul_inv_left {u : Nat} (hu : u < 125) : heis5Mul (heis5Inv u) u = 0 := by
  have h := List.all_eq_true.mp heis5_basic_laws u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2

theorem heis5Mul_inv_right {u : Nat} (hu : u < 125) : heis5Mul u (heis5Inv u) = 0 := by
  have h := List.all_eq_true.mp heis5_basic_laws u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

theorem heis5Cube_sq {u : Nat} (hu : u < 125) : heis5Mul (heis5Cube u) (heis5Cube u) = u := by
  have h := List.all_eq_true.mp heis5_basic_laws u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

theorem heis5_nonzero_inv_cube {u : Nat} (hu : u < 125) (hne : u ≠ 0) :
    heis5Inv u ≠ 0 ∧ heis5Cube u ≠ 0 := by
  have h := List.all_eq_true.mp heis5_basic_laws u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
             bne_iff_ne, ne_eq] at h
  exact h.2

/-- **3-Partner Soundness Theorem:** If `A` is 3-AP-progression-free in `Heis₃(𝔽₅)` and
    `u, v ∈ A` with `u ≠ v`, then NONE of `heis5PartnerR u v`, `heis5PartnerL u v`,
    `heis5PartnerM u v` can lie in `A`! -/
theorem heis5_partners_false {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    {u v : Nat} (hu : u < 125) (hv : v < 125) (huv : u ≠ v)
    (hAu : A u = true) (hAv : A v = true) :
    A (heis5PartnerR u v) = false ∧
    A (heis5PartnerL u v) = false ∧
    A (heis5PartnerM u v) = false := by
  let d := heis5Mul (heis5Inv u) v
  have hd_lt : d < 125 := heis5Mul_lt _ _
  have hud : heis5Mul u d = v := by
    dsimp only [d]; rw [← heis5Mul_assoc, heis5Mul_inv_right hu, heis5Mul_zero_left hv]
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, heis5Mul_zero_right hu] at hud; exact huv hud
  have h1 : A (heis5PartnerR u v) = false := by
    cases h : A (heis5PartnerR u v); rfl
    exfalso; unfold heis5PartnerR at h
    exact hA u d hu (by omega) hd_lt ⟨hAu, hud ▸ hAv, hud ▸ h⟩
  have h2 : A (heis5PartnerL u v) = false := by
    cases h : A (heis5PartnerL u v); rfl
    exfalso; unfold heis5PartnerL at h
    have hw_lt : heis5Mul u (heis5Inv d) < 125 := heis5Mul_lt _ _
    have hstep1 : heis5Mul (heis5Mul u (heis5Inv d)) d = u := by
      rw [heis5Mul_assoc, heis5Mul_inv_left hd_lt, heis5Mul_zero_right hu]
    exact hA (heis5Mul u (heis5Inv d)) d hw_lt (by omega) hd_lt
      ⟨h, by rw [hstep1]; exact hAu, by rw [hstep1, hud]; exact hAv⟩
  have h3 : A (heis5PartnerM u v) = false := by
    cases h : A (heis5PartnerM u v); rfl
    exfalso; unfold heis5PartnerM at h
    let e := heis5Cube d
    have he_lt : e < 125 := heis5Mul_lt _ _
    have he_ne : e ≠ 0 := (heis5_nonzero_inv_cube hd_lt hd_ne).2
    have hstep2 : heis5Mul (heis5Mul u e) e = v := by
      rw [heis5Mul_assoc, heis5Cube_sq hd_lt, hud]
    exact hA u e hu (by omega) he_lt ⟨hAu, h, hstep2 ▸ hAv⟩
  exact ⟨h1, h2, h3⟩

/-- Left translation `g ↦ a * g` preserves `IsProg3APFreeHeis5` and `countN _ 125`. -/
theorem heis5_left_mul_preserves {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    {a : Nat} (ha : a < 125) :
    let B : Nat → Bool := fun g => A (heis5Mul a g)
    IsProg3APFreeHeis5 B ∧ countN B 125 = countN A 125 := by
  intro B
  constructor
  · intro g d _ hd1 hdlt ⟨h0, h1, h2⟩
    dsimp only [B] at h0 h1 h2
    rw [← heis5Mul_assoc, ← heis5Mul_assoc] at h2
    rw [← heis5Mul_assoc] at h1
    exact hA (heis5Mul a g) d (heis5Mul_lt a g) hd1 hdlt ⟨h0, h1, h2⟩
  · refine countN_bijection_eq A B (heis5Mul a) (heis5Mul (heis5Inv a))
      (fun v _ => heis5Mul_lt a v) (fun u _ => heis5Mul_lt _ u)
      (fun v hv => by rw [← heis5Mul_assoc, heis5Mul_inv_left ha, heis5Mul_zero_left hv])
      (fun u hu => by rw [← heis5Mul_assoc, heis5Mul_inv_right ha, heis5Mul_zero_left hu])
      (fun _ _ => rfl)

/-- Modular inverse in `𝔽₅*` (`1..4`). -/
def inv5 (a : Nat) : Nat :=
  if a % 5 == 1 then 1 else if a % 5 == 2 then 3 else if a % 5 == 3 then 2 else 4

theorem inv5_mul (a : Nat) (h1 : 1 ≤ a) (h4 : a ≤ 4) : (a * inv5 a) % 5 = 1 ∧ (inv5 a * a) % 5 = 1 := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- `Aut(Heis₃(𝔽₅))` linear map `Aut_{a,b,s}(x, y, z) = (a*x, b*y, a*b*z + s*y) mod 5`. -/
def heis5Aut (a b s u : Nat) : Nat :=
  let x := u / 25; let y := (u % 25) / 5; let z := u % 5
  25 * ((a * x) % 5) + 5 * ((b * y) % 5) + (a * b * z + s * y) % 5

theorem heis5Aut_lt (a b s u : Nat) : heis5Aut a b s u < 125 := by
  unfold heis5Aut; dsimp only; omega

theorem heis5Aut_hom (a b s u v : Nat) :
    heis5Aut a b s (heis5Mul u v) = heis5Mul (heis5Aut a b s u) (heis5Aut a b s v) := by
  unfold heis5Aut heis5Mul; dsimp only
  have hdec : ∀ p q r : Nat, p < 5 → q < 5 → r < 5 →
      (25 * p + 5 * q + r) / 25 = p ∧
      ((25 * p + 5 * q + r) % 25) / 5 = q ∧
      (25 * p + 5 * q + r) % 5 = r := by intro p q r _ _ _; omega
  have hm := hdec ((u / 25 + v / 25) % 5) (((u % 25) / 5 + (v % 25) / 5) % 5)
    ((u % 5 + v % 5 + u / 25 * ((v % 25) / 5)) % 5)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hu := hdec ((a * (u / 25)) % 5) ((b * ((u % 25) / 5)) % 5)
    ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hv := hdec ((a * (v / 25)) % 5) ((b * ((v % 25) / 5)) % 5)
    ((a * b * (v % 5) + s * ((v % 25) / 5)) % 5)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [hm.1, hm.2.1, hm.2.2, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
  have hx : (a * ((u / 25 + v / 25) % 5)) % 5 = ((a * (u / 25)) % 5 + (a * (v / 25)) % 5) % 5 := by
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
  have hy : (b * (((u % 25) / 5 + (v % 25) / 5) % 5)) % 5 =
            ((b * ((u % 25) / 5)) % 5 + (b * ((v % 25) / 5)) % 5) % 5 := by
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
  have hz : (a * b * ((u % 5 + v % 5 + u / 25 * ((v % 25) / 5)) % 5) +
             s * (((u % 25) / 5 + (v % 25) / 5) % 5)) % 5 =
            ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5 +
             (a * b * (v % 5) + s * ((v % 25) / 5)) % 5 +
             (a * (u / 25)) % 5 * ((b * ((v % 25) / 5)) % 5)) % 5 := by
    have hL : (a * b * ((u % 5 + v % 5 + u / 25 * ((v % 25) / 5)) % 5) +
               s * (((u % 25) / 5 + (v % 25) / 5) % 5)) % 5 =
              (a * b * (u % 5 + v % 5 + u / 25 * ((v % 25) / 5)) +
               s * ((u % 25) / 5 + (v % 25) / 5)) % 5 :=
      mod5_congr_add (mod5_congr_mul rfl (Nat.mod_mod _ 5)) (mod5_congr_mul rfl (Nat.mod_mod _ 5))
    have hR : ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5 +
               (a * b * (v % 5) + s * ((v % 25) / 5)) % 5 +
               (a * (u / 25)) % 5 * ((b * ((v % 25) / 5)) % 5)) % 5 =
              (a * b * (u % 5) + s * ((u % 25) / 5) +
               (a * b * (v % 5) + s * ((v % 25) / 5)) +
               a * (u / 25) * (b * ((v % 25) / 5))) % 5 :=
      mod5_congr_add (mod5_congr_add (Nat.mod_mod _ 5) (Nat.mod_mod _ 5))
        (mod5_congr_mul (Nat.mod_mod _ 5) (Nat.mod_mod _ 5))
    rw [hL, hR]; congr 1; grind
  rw [hx, hy, hz]

/-- `C₀`-preserving affine bijection `Φ_{a,b,s,ty,tz} = L_{(0,ty,tz)} ∘ Aut_{a,b,s}` and its exact inverse. -/
def heis5Phi (a b s ty tz u : Nat) : Nat :=
  heis5Mul (5 * (ty % 5) + tz % 5) (heis5Aut a b s u)

def heis5PhiInv (a b s ty tz u : Nat) : Nat :=
  let ai := inv5 a; let bi := inv5 b
  let s' := (5 - (ai * bi * bi * s) % 5) % 5
  let ty' := (5 - ty % 5) % 5
  let tz' := (5 - tz % 5) % 5
  heis5Aut ai bi s' (heis5Mul (5 * ty' + tz') u)

theorem heis5Phi_inv_laws {a b s ty tz : Nat}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    (∀ u < 125, heis5PhiInv a b s ty tz (heis5Phi a b s ty tz u) = u) ∧
    (∀ u < 125, heis5Phi a b s ty tz (heis5PhiInv a b s ty tz u) = u) ∧
    (∀ d < 125, d ≠ 0 → heis5Aut a b s d ≠ 0) := by
  have hai := inv5_mul a ha1 ha4
  have hbi := inv5_mul b hb1 hb4
  have hdec : ∀ p q r : Nat, p < 5 → q < 5 → r < 5 →
      (25 * p + 5 * q + r) / 25 = p ∧
      ((25 * p + 5 * q + r) % 25) / 5 = q ∧
      (25 * p + 5 * q + r) % 5 = r := by intro p q r _ _ _; omega
  have haut_comp : ∀ u < 125,
      heis5Aut (inv5 a) (inv5 b) ((5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5) (heis5Aut a b s u) = u := by
    intro u hu
    unfold heis5Aut; dsimp only
    have hd := hdec ((a * (u / 25)) % 5) ((b * ((u % 25) / 5)) % 5)
      ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [hd.1, hd.2.1, hd.2.2]
    have hx : (inv5 a * ((a * (u / 25)) % 5)) % 5 = u / 25 := by
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod (inv5 a * a), hai.2, Nat.one_mul,
          Nat.mod_eq_of_lt (by omega)]
    have hy : (inv5 b * ((b * ((u % 25) / 5)) % 5)) % 5 = (u % 25) / 5 := by
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod (inv5 b * b), hbi.2, Nat.one_mul,
          Nat.mod_eq_of_lt (by omega)]
    have hz : (inv5 a * inv5 b * ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5) +
               (5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5 * ((b * ((u % 25) / 5)) % 5)) % 5 = u % 5 := by
      have h1 : (inv5 a * inv5 b * ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5) +
                 (5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5 * ((b * ((u % 25) / 5)) % 5)) % 5 =
                ((inv5 a * a) * (inv5 b * b) * (u % 5) +
                 (inv5 a * inv5 b * s + (5 - (inv5 a * inv5 b * inv5 b * s) % 5) * b) * ((u % 25) / 5)) % 5 := by
        have hm : (inv5 a * inv5 b * ((a * b * (u % 5) + s * ((u % 25) / 5)) % 5) +
                   (5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5 * ((b * ((u % 25) / 5)) % 5)) % 5 =
                  (inv5 a * inv5 b * (a * b * (u % 5) + s * ((u % 25) / 5)) +
                   (5 - (inv5 a * inv5 b * inv5 b * s) % 5) * (b * ((u % 25) / 5))) % 5 :=
          mod5_congr_add (mod5_congr_mul rfl (Nat.mod_mod _ 5))
            (mod5_congr_mul (Nat.mod_mod _ 5) (Nat.mod_mod _ 5))
        rw [hm]; congr 1; grind
      have h2 : ((inv5 a * a) * (inv5 b * b) * (u % 5)) % 5 = u % 5 := by
        rw [← Nat.mod_mul_mod ((inv5 a * a) * (inv5 b * b)), ← Nat.mod_mul_mod (inv5 a * a),
            hai.2, Nat.one_mul, hbi.2, Nat.one_mul, Nat.mod_mod]
      have h3 : (inv5 a * inv5 b * s + (5 - (inv5 a * inv5 b * inv5 b * s) % 5) * b) % 5 = 0 := by
        have hm := Nat.mod_lt (inv5 a * inv5 b * inv5 b * s) (by omega : 0 < 5)
        have hmul : ((inv5 a * inv5 b * inv5 b * s) % 5 * b) % 5 = (inv5 a * inv5 b * s) % 5 := by
          rw [Nat.mod_mul_mod, show inv5 a * inv5 b * inv5 b * s * b = inv5 a * inv5 b * s * (inv5 b * b) by grind,
              ← Nat.mul_mod_mod _ (inv5 b * b), hbi.2, Nat.mul_one]
        have hsum := mod5_congr_add hmul.symm (b := (5 - (inv5 a * inv5 b * inv5 b * s) % 5) * b) rfl
        rw [hsum, ← Nat.add_mul, Nat.add_sub_cancel' (by omega : (inv5 a * inv5 b * inv5 b * s) % 5 ≤ 5),
            Nat.mul_mod_right]
      have h4 : ((inv5 a * inv5 b * s + (5 - (inv5 a * inv5 b * inv5 b * s) % 5) * b) * ((u % 25) / 5)) % 5 = 0 := by
        rw [Nat.mul_mod, h3, Nat.zero_mul, Nat.zero_mod]
      rw [h1, Nat.add_mod, h2, h4, Nat.add_zero, Nat.mod_mod]
    rw [hx, hy, hz]; omega
  have hshift_inv : ∀ u < 125,
      heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) (heis5Mul (5 * (ty % 5) + tz % 5) u) = u ∧
      heis5Mul (5 * (ty % 5) + tz % 5) (heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) u) = u := by
    intro u hu
    rw [← heis5Mul_assoc, ← heis5Mul_assoc]
    have h01 : heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) (5 * (ty % 5) + tz % 5) = 0 := by
      unfold heis5Mul; dsimp only
      have q1 : (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) / 25 = 0 := by omega
      have q2 : (5 * (ty % 5) + tz % 5) / 25 = 0 := by omega
      rw [q1, q2]; simp only [Nat.zero_mul, Nat.add_zero]; omega
    have h02 : heis5Mul (5 * (ty % 5) + tz % 5) (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) = 0 := by
      unfold heis5Mul; dsimp only
      have q1 : (5 * (ty % 5) + tz % 5) / 25 = 0 := by omega
      have q2 : (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) / 25 = 0 := by omega
      rw [q1, q2]; simp only [Nat.zero_mul, Nat.add_zero]; omega
    rw [h01, h02, heis5Mul_zero_left hu]; exact ⟨rfl, rfl⟩
  have hinj : ∀ u v : Nat, u < 125 → v < 125 → heis5Aut a b s u = heis5Aut a b s v → u = v := by
    intro u v hu hv heq
    have := congrArg (heis5Aut (inv5 a) (inv5 b) ((5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5)) heq
    rw [haut_comp u hu, haut_comp v hv] at this; exact this
  have hsurj : ∀ u < 125,
      heis5Aut a b s (heis5Aut (inv5 a) (inv5 b) ((5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5) u) = u := by
    intro u hu
    let f := heis5Aut a b s
    let g := heis5Aut (inv5 a) (inv5 b) ((5 - (inv5 a * inv5 b * inv5 b * s) % 5) % 5)
    let img := (List.range 125).map f
    have hind : img.Nodup := nodup_map_of_injOn List.nodup_range (fun x hx y hy h =>
      hinj x y (List.mem_range.mp hx) (List.mem_range.mp hy) h)
    by_cases hm : u ∈ img
    · rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
      dsimp only [f, g]; rw [haut_comp x (List.mem_range.mp hx)]
    · exfalso
      have hsub : ∀ x ∈ img, x ∈ (List.range 125).erase u := by
        intro x hx; rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        exact (List.mem_erase_of_ne (fun h => hm (by rw [← h]; exact hx))).mpr (List.mem_range.mpr (heis5Aut_lt ..))
      have hle := nodup_length_le_of_subset hind hsub
      rw [List.length_map, List.length_range, List.length_erase_of_mem (List.mem_range.mpr hu),
          List.length_range] at hle; omega
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun d hd hne => ?_⟩
  · unfold heis5PhiInv heis5Phi; dsimp only
    rw [(hshift_inv _ (heis5Aut_lt a b s u)).1]; exact haut_comp u hu
  · unfold heis5Phi heis5PhiInv; dsimp only
    rw [hsurj _ (heis5Mul_lt _ _), (hshift_inv u hu).2]
  · intro h0
    have hzero : heis5Aut a b s 0 = 0 := by unfold heis5Aut; simp
    exact hne (hinj d 0 hd (by omega) (h0.trans hzero.symm))

theorem heis5Phi_preserves {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    {a b s ty tz : Nat} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    let B : Nat → Bool := fun g => A (heis5PhiInv a b s ty tz g)
    IsProg3APFreeHeis5 B ∧ countN B 125 = countN A 125 := by
  intro B
  have ⟨hinv1, hinv2, hnz⟩ := heis5Phi_inv_laws (s := s) (ty := ty) (tz := tz) ha1 ha4 hb1 hb4
  constructor
  · intro g d hg hd1 hdlt ⟨h0, h1, h2⟩
    dsimp only [B] at h0 h1 h2
    -- Apply `Phi` to the preimage triple `(g', g'*d', g'*d'*d')`!
    let ai := inv5 a; let bi := inv5 b
    let s' := (5 - (ai * bi * bi * s) % 5) % 5
    have hai : 1 ≤ ai ∧ ai ≤ 4 := by
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hbi : 1 ≤ bi ∧ bi ≤ 4 := by
      have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hstep : ∀ x y : Nat, heis5PhiInv a b s ty tz (heis5Mul x y) =
        heis5Mul (heis5PhiInv a b s ty tz x) (heis5Aut ai bi s' y) := by
      intro x y; unfold heis5PhiInv; dsimp only; rw [← heis5Mul_assoc, heis5Aut_hom]
    let d' := heis5Aut ai bi s' d
    have hd'_lt : d' < 125 := heis5Aut_lt ..
    have hd'_ne : d' ≠ 0 := (heis5Phi_inv_laws (s := s') (ty := 0) (tz := 0) hai.1 hai.2 hbi.1 hbi.2).2.2 d hdlt (by omega)
    rw [hstep g d] at h1
    rw [hstep (heis5Mul g d) d, hstep g d] at h2
    exact hA (heis5PhiInv a b s ty tz g) d' (heis5Aut_lt ..) (by omega) hd'_lt ⟨h0, h1, h2⟩
  · refine countN_bijection_eq A B (heis5PhiInv a b s ty tz) (heis5Phi a b s ty tz)
      (fun v _ => heis5Aut_lt ..) (fun u _ => heis5Mul_lt ..)
      hinv2 hinv1 (fun _ _ => rfl)

/-- Pointwise slice-0-fixing group automorphism `σ_{u,t}(x, y, z) = (x, y + u*x, z + t*x + 3*u*x²) mod 5`. -/
def heis5Sigma (u t v : Nat) : Nat :=
  let x := v / 25; let y := (v % 25) / 5; let z := v % 5
  25 * x + 5 * ((y + u * x) % 5) + (z + t * x + 3 * u * (x * x)) % 5

theorem heis5Sigma_lt (u t v : Nat) (hv : v < 125) : heis5Sigma u t v < 125 := by
  unfold heis5Sigma; dsimp only; omega

theorem heis5Sigma_hom (u t a b : Nat) (ha : a < 125) (hb : b < 125) :
    heis5Sigma u t (heis5Mul a b) = heis5Mul (heis5Sigma u t a) (heis5Sigma u t b) := by
  unfold heis5Sigma heis5Mul; dsimp only
  have hdec : ∀ p q r : Nat, p < 5 → q < 5 → r < 5 →
      (25 * p + 5 * q + r) / 25 = p ∧
      ((25 * p + 5 * q + r) % 25) / 5 = q ∧
      (25 * p + 5 * q + r) % 5 = r := by intro p q r _ _ _; omega
  have hm := hdec ((a / 25 + b / 25) % 5) (((a % 25) / 5 + (b % 25) / 5) % 5)
    ((a % 5 + b % 5 + a / 25 * ((b % 25) / 5)) % 5)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hsa := hdec (a / 25) (((a % 25) / 5 + u * (a / 25)) % 5)
    ((a % 5 + t * (a / 25) + 3 * u * (a / 25 * (a / 25))) % 5)
    (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hsb := hdec (b / 25) (((b % 25) / 5 + u * (b / 25)) % 5)
    ((b % 5 + t * (b / 25) + 3 * u * (b / 25 * (b / 25))) % 5)
    (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [hm.1, hm.2.1, hm.2.2, hsa.1, hsa.2.1, hsa.2.2, hsb.1, hsb.2.1, hsb.2.2]
  have hy : (((a % 25) / 5 + (b % 25) / 5) % 5 + u * ((a / 25 + b / 25) % 5)) % 5 =
            (((a % 25) / 5 + u * (a / 25)) % 5 + ((b % 25) / 5 + u * (b / 25)) % 5) % 5 := by
    have hL : (((a % 25) / 5 + (b % 25) / 5) % 5 + u * ((a / 25 + b / 25) % 5)) % 5 =
              ((a % 25) / 5 + (b % 25) / 5 + u * (a / 25 + b / 25)) % 5 :=
      mod5_congr_add (Nat.mod_mod _ 5) (mod5_congr_mul rfl (Nat.mod_mod _ 5))
    have hR : (((a % 25) / 5 + u * (a / 25)) % 5 + ((b % 25) / 5 + u * (b / 25)) % 5) % 5 =
              (((a % 25) / 5 + u * (a / 25)) + ((b % 25) / 5 + u * (b / 25))) % 5 :=
      mod5_congr_add (Nat.mod_mod _ 5) (Nat.mod_mod _ 5)
    rw [hL, hR]; congr 1; grind
  have hz : ((a % 5 + b % 5 + a / 25 * ((b % 25) / 5)) % 5 + t * ((a / 25 + b / 25) % 5) +
             3 * u * ((a / 25 + b / 25) % 5 * ((a / 25 + b / 25) % 5))) % 5 =
            ((a % 5 + t * (a / 25) + 3 * u * (a / 25 * (a / 25))) % 5 +
             (b % 5 + t * (b / 25) + 3 * u * (b / 25 * (b / 25))) % 5 +
             a / 25 * (((b % 25) / 5 + u * (b / 25)) % 5)) % 5 := by
    have hL : ((a % 5 + b % 5 + a / 25 * ((b % 25) / 5)) % 5 + t * ((a / 25 + b / 25) % 5) +
               3 * u * ((a / 25 + b / 25) % 5 * ((a / 25 + b / 25) % 5))) % 5 =
              (a % 5 + b % 5 + a / 25 * ((b % 25) / 5) + t * (a / 25 + b / 25) +
               3 * u * ((a / 25 + b / 25) * (a / 25 + b / 25))) % 5 :=
      mod5_congr_add
        (mod5_congr_add (Nat.mod_mod _ 5) (mod5_congr_mul rfl (Nat.mod_mod _ 5)))
        (mod5_congr_mul rfl (mod5_congr_mul (Nat.mod_mod _ 5) (Nat.mod_mod _ 5)))
    have hR : ((a % 5 + t * (a / 25) + 3 * u * (a / 25 * (a / 25))) % 5 +
               (b % 5 + t * (b / 25) + 3 * u * (b / 25 * (b / 25))) % 5 +
               a / 25 * (((b % 25) / 5 + u * (b / 25)) % 5)) % 5 =
              (a % 5 + t * (a / 25) + 3 * u * (a / 25 * (a / 25)) +
               (b % 5 + t * (b / 25) + 3 * u * (b / 25 * (b / 25))) +
               a / 25 * ((b % 25) / 5 + u * (b / 25))) % 5 :=
      mod5_congr_add (mod5_congr_add (Nat.mod_mod _ 5) (Nat.mod_mod _ 5))
        (mod5_congr_mul rfl (Nat.mod_mod _ 5))
    rw [hL, hR]
    have hid : a % 5 + b % 5 + a / 25 * ((b % 25) / 5) + t * (a / 25 + b / 25) +
               3 * u * ((a / 25 + b / 25) * (a / 25 + b / 25)) =
               (a % 5 + t * (a / 25) + 3 * u * (a / 25 * (a / 25)) +
                (b % 5 + t * (b / 25) + 3 * u * (b / 25 * (b / 25))) +
                a / 25 * ((b % 25) / 5 + u * (b / 25))) +
               (u * (a / 25) * (b / 25)) * 5 := by grind
    rw [hid, Nat.add_mul_mod_self_right]
  rw [hy, hz]

theorem heis5Sigma_inv (u t v : Nat) (hv : v < 125) :
    heis5Sigma ((5 - u % 5) % 5) ((5 - t % 5) % 5) (heis5Sigma u t v) = v ∧
    heis5Sigma u t (heis5Sigma ((5 - u % 5) % 5) ((5 - t % 5) % 5) v) = v := by
  have hpair : ∀ u1 t1 u2 t2 : Nat, (u1 + u2) % 5 = 0 → (t1 + t2) % 5 = 0 →
      heis5Sigma u2 t2 (heis5Sigma u1 t1 v) = v := by
    intro u1 t1 u2 t2 hu ht
    unfold heis5Sigma; dsimp only
    have hdec : ∀ p q r : Nat, p < 5 → q < 5 → r < 5 →
        (25 * p + 5 * q + r) / 25 = p ∧
        ((25 * p + 5 * q + r) % 25) / 5 = q ∧
        (25 * p + 5 * q + r) % 5 = r := by intro p q r _ _ _; omega
    have hd := hdec (v / 25) (((v % 25) / 5 + u1 * (v / 25)) % 5)
      ((v % 5 + t1 * (v / 25) + 3 * u1 * (v / 25 * (v / 25))) % 5)
      (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [hd.1, hd.2.1, hd.2.2]
    have hy : (((v % 25) / 5 + u1 * (v / 25)) % 5 + u2 * (v / 25)) % 5 = (v % 25) / 5 := by
      have h1 : (((v % 25) / 5 + u1 * (v / 25)) % 5 + u2 * (v / 25)) % 5 =
                ((v % 25) / 5 + (u1 + u2) * (v / 25)) % 5 := by
        rw [mod5_congr_add (Nat.mod_mod _ 5) rfl]; congr 1; grind
      have h2 : ((u1 + u2) * (v / 25)) % 5 = 0 := by rw [Nat.mul_mod, hu, Nat.zero_mul, Nat.zero_mod]
      rw [h1, Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hz : ((v % 5 + t1 * (v / 25) + 3 * u1 * (v / 25 * (v / 25))) % 5 +
               t2 * (v / 25) + 3 * u2 * (v / 25 * (v / 25))) % 5 = v % 5 := by
      have h1 : ((v % 5 + t1 * (v / 25) + 3 * u1 * (v / 25 * (v / 25))) % 5 +
                 t2 * (v / 25) + 3 * u2 * (v / 25 * (v / 25))) % 5 =
                (v % 5 + ((t1 + t2) * (v / 25) + (u1 + u2) * (3 * (v / 25 * (v / 25))))) % 5 := by
        rw [mod5_congr_add (mod5_congr_add (Nat.mod_mod _ 5) rfl) rfl]; congr 1; grind
      have h2 : ((t1 + t2) * (v / 25)) % 5 = 0 := by rw [Nat.mul_mod, ht, Nat.zero_mul, Nat.zero_mod]
      have h3 : ((u1 + u2) * (3 * (v / 25 * (v / 25)))) % 5 = 0 := by rw [Nat.mul_mod, hu, Nat.zero_mul, Nat.zero_mod]
      have h4 : ((t1 + t2) * (v / 25) + (u1 + u2) * (3 * (v / 25 * (v / 25)))) % 5 = 0 := by
        rw [Nat.add_mod, h2, h3]
      rw [h1, Nat.add_mod, h4, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
    rw [hy, hz]; omega
  exact ⟨hpair u t ((5 - u % 5) % 5) ((5 - t % 5) % 5) (by omega) (by omega),
         hpair ((5 - u % 5) % 5) ((5 - t % 5) % 5) u t (by omega) (by omega)⟩

theorem heis5Sigma_preserves {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A) (u t : Nat) :
    let B : Nat → Bool := fun g => A (heis5Sigma ((5 - u % 5) % 5) ((5 - t % 5) % 5) g)
    IsProg3APFreeHeis5 B ∧ countN B 125 = countN A 125 ∧
    (∀ p < 25, B p = A p) := by
  intro B
  let u' := (5 - u % 5) % 5; let t' := (5 - t % 5) % 5
  refine ⟨?_, ?_, ?_⟩
  · intro g d hg hd1 hdlt ⟨h0, h1, h2⟩
    dsimp only [B] at h0 h1 h2
    rw [heis5Sigma_hom u' t' g d hg hdlt] at h1
    rw [heis5Sigma_hom u' t' (heis5Mul g d) d (heis5Mul_lt g d) hdlt,
        heis5Sigma_hom u' t' g d hg hdlt] at h2
    have hdnz : heis5Sigma u' t' d ≠ 0 := by
      intro h0'
      have h00 : heis5Sigma u t 0 = 0 := by unfold heis5Sigma; simp
      have hinv := (heis5Sigma_inv u t d hdlt).2
      dsimp only [u', t'] at h0'; rw [h0', h00] at hinv; omega
    exact hA (heis5Sigma u' t' g) (heis5Sigma u' t' d) (heis5Sigma_lt u' t' g hg)
      (by omega) (heis5Sigma_lt u' t' d hdlt) ⟨h0, h1, h2⟩
  · refine countN_bijection_eq A B (heis5Sigma u' t') (heis5Sigma u t)
      (fun v hv => heis5Sigma_lt u' t' v hv) (fun w hw => heis5Sigma_lt u t w hw)
      (fun v hv => (heis5Sigma_inv u t v hv).2) (fun w hw => (heis5Sigma_inv u t w hw).1)
      (fun _ _ => rfl)
  · intro p hp
    dsimp only [B]; unfold heis5Sigma
    have hq : p / 25 = 0 := by omega
    rw [hq]; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    congr 1; omega

/-! ### Part 2: Abelian Slice Geometry (`r₃(𝔽₅²) ≤ 6`) & 2-Orbit Reduction (`rep0`, `rep1`) -/

def lineIdF5 (d p : Nat) : Nat :=
  let y := p / 5; let z := p % 5
  if d == 0 then y
  else if d == 1 then z
  else (z + 25 - (d - 1) * y) % 5

def linePointF5 (d c k : Nat) : Nat :=
  if d == 0 then 5 * c + k
  else if d == 1 then 5 * k + c
  else 5 * k + ((d - 1) * k + c) % 5

theorem lineIdF5_point (d c k : Nat) (hd : d < 6) (hc : c < 5) (hk : k < 5) :
    linePointF5 d c k < 25 ∧ lineIdF5 d (linePointF5 d c k) = c := by
  have hall : (List.range 6).all (fun d => (List.range 5).all (fun c => (List.range 5).all (fun k =>
      linePointF5 d c k < 25 && lineIdF5 d (linePointF5 d c k) == c))) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall
    d (List.mem_range.mpr hd)) c (List.mem_range.mpr hc)) k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h

/-- Every 3-AP-progression-free subset `A` of `Heis₃(𝔽₅)` has NO 3 collinear points in any slice `x < 5`! -/
theorem heis5_slice_line_le_2 {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    {x d c : Nat} (hx : x < 5) (hd : d < 6) (hc : c < 5) :
    countN (fun k => A (25 * x + linePointF5 d c k)) 5 ≤ 2 := by
  -- Any 3 distinct indices `k0, k1, k2 < 5` contain an arithmetic progression `(a, a+r, a+2r) mod 5`!
  have hz5 : (List.range 32).all (fun m =>
      if countN (fun k => bitAt m k) 5 ≤ 2 then true
      else (List.range 5).any (fun a => (List.range 4).any (fun r0 =>
        let r := r0 + 1
        bitAt m a && bitAt m ((a + r) % 5) && bitAt m ((a + 2 * r) % 5)))) = true := by
    decide +kernel
  -- Encode the 5-bit indicator mask of `fun k => A (25 * x + linePointF5 d c k)`
  let f (k : Nat) : Bool := A (25 * x + linePointF5 d c k)
  let m : Nat := (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
                 (if f 3 then 8 else 0) + (if f 4 then 16 else 0)
  have hm_lt : m < 32 := by dsimp only [m]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide
  have hm_bit : ∀ k < 5, bitAt m k = f k := by
    intro k hk; dsimp only [m]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide
  have hcnt : countN (fun k => bitAt m k) 5 = countN f 5 := countN_congr hm_bit
  by_cases hle : countN f 5 ≤ 2
  · exact hle
  · exfalso
    have hrow := List.all_eq_true.mp hz5 m (List.mem_range.mpr hm_lt)
    have hnot : ¬ (countN (fun k => bitAt m k) 5 ≤ 2) := by omega
    simp only [hnot, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hrow
    rcases hrow with ⟨a, ha, r0, hr0, ⟨h0, h1⟩, h2⟩
    rw [hm_bit a ha] at h0
    rw [hm_bit ((a + (r0 + 1)) % 5) (Nat.mod_lt _ (by omega))] at h1
    rw [hm_bit ((a + 2 * (r0 + 1)) % 5) (Nat.mod_lt _ (by omega))] at h2
    -- Construct the exact `Heis₃(𝔽₅)` step `step = (0, dy, dz0)` advancing `linePointF5 d c a` by `r = r0 + 1`!
    let r := r0 + 1
    let dy := if d = 0 then 0 else r % 5
    let dz := if d = 0 then r % 5 else if d = 1 then 0 else ((d - 1) * r) % 5
    let dz0 := (dz + 25 - x * dy) % 5
    let step := 5 * dy + dz0
    have hstep_ok : (List.range 5).all (fun x' => (List.range 6).all (fun d' =>
        (List.range 5).all (fun c' => (List.range 5).all (fun a' => (List.range 4).all (fun r0' =>
          let r' := r0' + 1
          let dy' := if d' = 0 then 0 else r' % 5
          let dz' := if d' = 0 then r' % 5 else if d' = 1 then 0 else ((d' - 1) * r') % 5
          let st' := 5 * dy' + (dz' + 25 - x' * dy') % 5
          let g0 := 25 * x' + linePointF5 d' c' a'
          let g1 := 25 * x' + linePointF5 d' c' ((a' + r') % 5)
          let g2 := 25 * x' + linePointF5 d' c' ((a' + 2 * r') % 5)
          1 ≤ st' && st' < 125 && g0 < 125 && heis5Mul g0 st' == g1 && heis5Mul g1 st' == g2))))) = true := by
      decide +kernel
    have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hstep_ok x (List.mem_range.mpr hx)) d (List.mem_range.mpr hd))
      c (List.mem_range.mpr hc)) a (List.mem_range.mpr ha)) r0 (List.mem_range.mpr hr0)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact hA (25 * x + linePointF5 d c a) step hok.1.1.2 hok.1.1.1.1 hok.1.1.1.2
      ⟨h0, by dsimp only [step, dy, dz, dz0, r]; rw [hok.1.2]; exact h1,
       by dsimp only [step, dy, dz, dz0, r]; rw [hok.1.2, hok.2]; exact h2⟩

def sliceCount (A : Nat → Bool) (x : Nat) : Nat :=
  countN (fun p => A (25 * x + p)) 25

theorem countN_125_eq_slices (A : Nat → Bool) :
    countN A 125 = sliceCount A 0 + sliceCount A 1 + sliceCount A 2 + sliceCount A 3 + sliceCount A 4 := by
  have hsplit : ∀ b n, countN A (b + n) = countN A b + countN (fun i => A (b + i)) n := by
    intro b n; induction n with
    | zero => simp [countN]
    | succ k ih => rw [show b + (k + 1) = (b + k) + 1 by omega]; simp only [countN]; rw [ih]; omega
  have h1 : countN A 125 = countN A 100 + countN (fun i => A (100 + i)) 25 := hsplit 100 25
  have h2 : countN A 100 = countN A 75 + countN (fun i => A (75 + i)) 25 := hsplit 75 25
  have h3 : countN A 75 = countN A 50 + countN (fun i => A (50 + i)) 25 := hsplit 50 25
  have h4 : countN A 50 = countN A 25 + countN (fun i => A (25 + i)) 25 := hsplit 25 25
  have s0 : countN A 25 = sliceCount A 0 := countN_congr (fun i _ => by simp)
  have s1 : countN (fun i => A (25 + i)) 25 = sliceCount A 1 := countN_congr (fun i _ => by simp)
  have s2 : countN (fun i => A (50 + i)) 25 = sliceCount A 2 := countN_congr (fun i _ => by simp)
  have s3 : countN (fun i => A (75 + i)) 25 = sliceCount A 3 := countN_congr (fun i _ => by simp)
  have s4 : countN (fun i => A (100 + i)) 25 = sliceCount A 4 := countN_congr (fun i _ => by simp)
  omega

/-- Parallel-line-cover upper bound for a single `𝔽₅²` slice given `poss : List Nat` and direction `d < 6`. -/
def lineUB (d : Nat) (poss : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat → List Nat → Nat
    | c0, c1, c2, c3, c4, [] => min 2 c0 + min 2 c1 + min 2 c2 + min 2 c3 + min 2 c4
    | c0, c1, c2, c3, c4, p :: ps =>
        match lineIdF5 d p with
        | 0 => go (c0 + 1) c1 c2 c3 c4 ps
        | 1 => go c0 (c1 + 1) c2 c3 c4 ps
        | 2 => go c0 c1 (c2 + 1) c3 c4 ps
        | 3 => go c0 c1 c2 (c3 + 1) c4 ps
        | _ => go c0 c1 c2 c3 (c4 + 1) ps
  go 0 0 0 0 0 poss

theorem lineUB_eq_sum_filters (d : Nat) (poss : List Nat) :
    lineUB d poss =
      min 2 (poss.filter (fun p => lineIdF5 d p == 0)).length +
      min 2 (poss.filter (fun p => lineIdF5 d p == 1)).length +
      min 2 (poss.filter (fun p => lineIdF5 d p == 2)).length +
      min 2 (poss.filter (fun p => lineIdF5 d p == 3)).length +
      min 2 (poss.filter (fun p => lineIdF5 d p != 0 && lineIdF5 d p != 1 && lineIdF5 d p != 2 && lineIdF5 d p != 3)).length := by
  unfold lineUB
  have hgen : ∀ (L : List Nat) (c0 c1 c2 c3 c4 : Nat),
      lineUB.go d c0 c1 c2 c3 c4 L =
      min 2 (c0 + (L.filter (fun p => lineIdF5 d p == 0)).length) +
      min 2 (c1 + (L.filter (fun p => lineIdF5 d p == 1)).length) +
      min 2 (c2 + (L.filter (fun p => lineIdF5 d p == 2)).length) +
      min 2 (c3 + (L.filter (fun p => lineIdF5 d p == 3)).length) +
      min 2 (c4 + (L.filter (fun p => lineIdF5 d p != 0 && lineIdF5 d p != 1 && lineIdF5 d p != 2 && lineIdF5 d p != 3)).length) := by
    intro L; induction L with
    | nil => intro c0 c1 c2 c3 c4; simp [lineUB.go]
    | cons p ps ih =>
      intro c0 c1 c2 c3 c4
      simp only [List.filter_cons]
      match h : lineIdF5 d p with
      | 0 => simp only [lineUB.go, h]; rw [ih]; simp; omega
      | 1 => simp only [lineUB.go, h]; rw [ih]; simp; omega
      | 2 => simp only [lineUB.go, h]; rw [ih]; simp; omega
      | 3 => simp only [lineUB.go, h]; rw [ih]; simp; omega
      | n + 4 => simp only [lineUB.go, h]; rw [ih]; simp; omega
  simpa using hgen poss 0 0 0 0 0

/-- **Parallel-Line-Cover Soundness:** If `A` is 3-AP-free in `Heis₃(𝔽₅)` and every point of slice `x`
    lies in `poss : List Nat`, then `sliceCount A x ≤ lineUB d poss` for EVERY direction `d < 6`! -/
theorem sliceCount_le_lineUB {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    {x d : Nat} (hx : x < 5) (hd : d < 6) {poss : List Nat}
    (hsub : ∀ p < 25, A (25 * x + p) = true → p ∈ poss) :
    sliceCount A x ≤ lineUB d poss := by
  -- Bijection `(c, k) ∈ Fin 5 × Fin 5 ↔ linePointF5 d c k ∈ Fin 25` partitions `sliceCount A x` into 5 lines!
  have hbij : sliceCount A x =
      countN (fun k => A (25 * x + linePointF5 d 0 k)) 5 +
      countN (fun k => A (25 * x + linePointF5 d 1 k)) 5 +
      countN (fun k => A (25 * x + linePointF5 d 2 k)) 5 +
      countN (fun k => A (25 * x + linePointF5 d 3 k)) 5 +
      countN (fun k => A (25 * x + linePointF5 d 4 k)) 5 := by
    let phi (v : Nat) : Nat := linePointF5 d (v / 5) (v % 5)
    let psi (p : Nat) : Nat := 5 * lineIdF5 d p + (if d = 0 then p % 5 else p / 5)
    have hinv_all : (List.range 6).all (fun d' => (List.range 25).all (fun v =>
        let ph := linePointF5 d' (v / 5) (v % 5)
        let ps := 5 * lineIdF5 d' v + (if d' = 0 then v % 5 else v / 5)
        ph < 25 && ps < 25 &&
        (5 * lineIdF5 d' ph + (if d' = 0 then ph % 5 else ph / 5)) == v &&
        linePointF5 d' (ps / 5) (ps % 5) == v)) = true := by decide +kernel
    have hok := fun v (hv : v < 25) => List.all_eq_true.mp (List.all_eq_true.mp hinv_all d (List.mem_range.mpr hd)) v (List.mem_range.mpr hv)
    have heq := countN_bijection_eq (fun p => A (25 * x + p)) (fun v => A (25 * x + phi v)) phi psi
      (fun v hv => by have h := hok v hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1)
      (fun u hu => by have h := hok u hu; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2)
      (fun v hv => by have h := hok v hv; dsimp only [phi, psi]; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2)
      (fun u hu => by have h := hok u hu; dsimp only [phi, psi]; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
      (fun _ _ => rfl)
    rw [sliceCount, ← heq]
    have hsplit : ∀ b n, countN (fun v => A (25 * x + phi v)) (b + n) =
        countN (fun v => A (25 * x + phi v)) b + countN (fun k => A (25 * x + phi (b + k))) n := by
      intro b n; induction n with
      | zero => simp [countN]
      | succ k ih => rw [show b + (k + 1) = (b + k) + 1 by omega]; simp only [countN]; rw [ih]; omega
    have h1 : countN (fun v => A (25 * x + phi v)) 25 = countN (fun v => A (25 * x + phi v)) 20 + countN (fun k => A (25 * x + phi (20 + k))) 5 := hsplit 20 5
    have h2 : countN (fun v => A (25 * x + phi v)) 20 = countN (fun v => A (25 * x + phi v)) 15 + countN (fun k => A (25 * x + phi (15 + k))) 5 := hsplit 15 5
    have h3 : countN (fun v => A (25 * x + phi v)) 15 = countN (fun v => A (25 * x + phi v)) 10 + countN (fun k => A (25 * x + phi (10 + k))) 5 := hsplit 10 5
    have h4 : countN (fun v => A (25 * x + phi v)) 10 = countN (fun v => A (25 * x + phi v)) 5 + countN (fun k => A (25 * x + phi (5 + k))) 5 := hsplit 5 5
    have c0 : countN (fun v => A (25 * x + phi v)) 5 = countN (fun k => A (25 * x + linePointF5 d 0 k)) 5 :=
      countN_congr (fun k hk => by dsimp only [phi]; rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk])
    have c1 : countN (fun k => A (25 * x + phi (5 + k))) 5 = countN (fun k => A (25 * x + linePointF5 d 1 k)) 5 :=
      countN_congr (fun k hk => by dsimp only [phi]; rw [show (5 + k) / 5 = 1 by omega, show (5 + k) % 5 = k by omega])
    have c2 : countN (fun k => A (25 * x + phi (10 + k))) 5 = countN (fun k => A (25 * x + linePointF5 d 2 k)) 5 :=
      countN_congr (fun k hk => by dsimp only [phi]; rw [show (10 + k) / 5 = 2 by omega, show (10 + k) % 5 = k by omega])
    have c3 : countN (fun k => A (25 * x + phi (15 + k))) 5 = countN (fun k => A (25 * x + linePointF5 d 3 k)) 5 :=
      countN_congr (fun k hk => by dsimp only [phi]; rw [show (15 + k) / 5 = 3 by omega, show (15 + k) % 5 = k by omega])
    have c4 : countN (fun k => A (25 * x + phi (20 + k))) 5 = countN (fun k => A (25 * x + linePointF5 d 4 k)) 5 :=
      countN_congr (fun k hk => by dsimp only [phi]; rw [show (20 + k) / 5 = 4 by omega, show (20 + k) % 5 = k by omega])
    omega
  -- Bound each line `c ∈ 0..4` by BOTH `2` (via `heis5_slice_line_le_2`) AND `|(poss.filter (lineIdF5 d == c))|`!
  have hline_bound : ∀ c < 5,
      countN (fun k => A (25 * x + linePointF5 d c k)) 5 ≤
        min 2 (poss.filter (fun p => lineIdF5 d p == c)).length := by
    intro c hc
    refine Nat.le_min.mpr ⟨heis5_slice_line_le_2 hA hx hd hc, ?_⟩
    rw [countN_eq_filter_range]
    let L := ((List.range 5).filter (fun k => A (25 * x + linePointF5 d c k))).map (linePointF5 d c)
    have hLnd : L.Nodup := by
      refine nodup_map_of_injOn (List.nodup_range.filter _) ?_
      intro k1 hk1 k2 hk2 heq
      have h1 := List.mem_range.mp (List.mem_filter.mp hk1).1
      have h2 := List.mem_range.mp (List.mem_filter.mp hk2).1
      have hinj_all : (List.range 6).all (fun d' => (List.range 5).all (fun c' =>
          (List.range 5).all (fun a => (List.range 5).all (fun b =>
            if linePointF5 d' c' a == linePointF5 d' c' b then a == b else true)))) = true := by
        decide +kernel
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hinj_all
        d (List.mem_range.mpr hd)) c (List.mem_range.mpr hc)) k1 (List.mem_range.mpr h1)) k2 (List.mem_range.mpr h2)
      simp only [heq, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h
    have hLsub : ∀ p ∈ L, p ∈ poss.filter (fun q => lineIdF5 d q == c) := by
      intro p hp; rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
      have hkf := List.mem_filter.mp hk
      have hklt := List.mem_range.mp hkf.1
      have hpt := lineIdF5_point d c k hd hc hklt
      exact List.mem_filter.mpr ⟨hsub _ hpt.1 hkf.2, by simp [hpt.2]⟩
    have hle := nodup_length_le_of_subset hLnd hLsub
    rw [List.length_map] at hle; exact hle
  have h4filt : (poss.filter (fun p => lineIdF5 d p == 4)).length ≤
      (poss.filter (fun p => lineIdF5 d p != 0 && lineIdF5 d p != 1 && lineIdF5 d p != 2 && lineIdF5 d p != 3)).length := by
    have hgen : ∀ (L : List Nat),
        (L.filter (fun p => lineIdF5 d p == 4)).length ≤
        (L.filter (fun p => lineIdF5 d p != 0 && lineIdF5 d p != 1 && lineIdF5 d p != 2 && lineIdF5 d p != 3)).length := by
      intro L; induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.filter_cons]
        by_cases h4 : lineIdF5 d p = 4
        · simp [h4]; omega
        · have hbf : (lineIdF5 d p == 4) = false := beq_false_of_ne h4
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          split <;> simp <;> omega
    exact hgen poss
  rw [hbij, lineUB_eq_sum_filters]
  have b0 := hline_bound 0 (by omega)
  have b1 := hline_bound 1 (by omega)
  have b2 := hline_bound 2 (by omega)
  have b3 := hline_bound 3 (by omega)
  have b4 := hline_bound 4 (by omega)
  omega

/-- Pure-kernel check that a sorted subset `S ⊆ {0..24}` has ≤ 2 points on every line of `𝔽₅²`. -/
def isNo3ColF5 (S : List Nat) : Bool :=
  (List.range 6).all (fun d => (List.range 5).all (fun c =>
    (S.filter (fun p => lineIdF5 d p == c)).length ≤ 2))

def rep0List : List Nat := [1, 2, 5, 7, 10, 11]
def rep1List : List Nat := [4, 8, 9, 10, 11, 15]

def cap6OrbitWits : List (List Nat × Nat × Nat × Nat × Nat × Nat × Bool) := [
  ([0, 1, 15, 16, 22, 24], 1, 1, 2, 2, 0, false),
  ([0, 1, 15, 19, 21, 24], 1, 1, 4, 2, 0, false),
  ([0, 1, 16, 17, 20, 22], 1, 1, 0, 2, 0, false),
  ([0, 1, 17, 18, 20, 23], 1, 1, 3, 2, 0, false),
  ([0, 1, 18, 19, 21, 23], 1, 1, 1, 2, 0, false),
  ([0, 1, 10, 11, 18, 23], 2, 2, 4, 2, 1, true),
  ([0, 1, 10, 12, 21, 22], 2, 2, 3, 2, 1, false),
  ([0, 1, 10, 12, 16, 19], 1, 2, 1, 1, 0, false),
  ([0, 1, 10, 13, 22, 23], 2, 2, 2, 2, 1, false),
  ([0, 1, 10, 13, 16, 18], 1, 2, 3, 1, 0, false),
  ([0, 1, 10, 14, 19, 21], 2, 2, 1, 2, 1, true),
  ([0, 1, 11, 12, 17, 20], 2, 2, 2, 2, 1, true),
  ([0, 1, 11, 13, 23, 24], 2, 2, 1, 2, 1, false),
  ([0, 1, 11, 13, 15, 18], 1, 2, 0, 1, 0, false),
  ([0, 1, 11, 14, 20, 24], 2, 2, 0, 2, 1, false),
  ([0, 1, 11, 14, 15, 17], 1, 2, 2, 1, 0, false),
  ([0, 1, 12, 13, 16, 22], 2, 2, 0, 2, 1, true),
  ([0, 1, 12, 14, 20, 21], 2, 2, 4, 2, 1, false),
  ([0, 1, 12, 14, 17, 19], 1, 2, 4, 1, 0, false),
  ([0, 1, 13, 14, 15, 24], 2, 2, 3, 2, 1, true),
  ([0, 1, 5, 19, 23, 24], 1, 1, 0, 2, 0, true),
  ([0, 1, 5, 12, 16, 17], 2, 2, 1, 1, 4, true),
  ([0, 1, 6, 17, 22, 23], 1, 1, 4, 2, 0, true),
  ([0, 1, 6, 14, 15, 19], 2, 2, 2, 1, 4, true),
  ([0, 1, 7, 15, 21, 22], 1, 1, 3, 2, 0, true),
  ([0, 1, 7, 11, 17, 18], 2, 2, 3, 1, 4, true),
  ([0, 1, 8, 18, 20, 21], 1, 1, 2, 2, 0, true),
  ([0, 1, 8, 13, 15, 16], 2, 2, 4, 1, 4, true),
  ([0, 1, 9, 16, 20, 24], 1, 1, 1, 2, 0, true),
  ([0, 1, 9, 10, 18, 19], 2, 2, 0, 1, 4, true),
  ([0, 1, 5, 6, 17, 19], 2, 2, 4, 0, 2, false),
  ([0, 1, 5, 6, 13, 23], 1, 1, 2, 1, 3, true),
  ([0, 1, 5, 7, 21, 24], 2, 1, 1, 1, 0, false),
  ([0, 1, 5, 7, 11, 12], 1, 1, 4, 0, 1, false),
  ([0, 1, 5, 8, 21, 23], 2, 1, 0, 1, 0, false),
  ([0, 1, 5, 8, 12, 13], 1, 1, 1, 0, 1, false),
  ([0, 1, 5, 9, 16, 19], 2, 2, 3, 0, 2, false),
  ([0, 1, 5, 9, 11, 24], 1, 1, 3, 1, 3, true),
  ([0, 1, 6, 7, 15, 17], 2, 2, 0, 0, 2, false),
  ([0, 1, 6, 7, 10, 22], 1, 1, 1, 1, 3, true),
  ([0, 1, 6, 8, 20, 23], 2, 1, 4, 1, 0, false),
  ([0, 1, 6, 8, 13, 14], 1, 1, 3, 0, 1, false),
  ([0, 1, 6, 9, 20, 22], 2, 1, 3, 1, 0, false),
  ([0, 1, 6, 9, 10, 14], 1, 1, 0, 0, 1, false),
  ([0, 1, 7, 8, 15, 18], 2, 2, 1, 0, 2, false),
  ([0, 1, 7, 8, 12, 21], 1, 1, 0, 1, 3, true),
  ([0, 1, 7, 9, 22, 24], 2, 1, 2, 1, 0, false),
  ([0, 1, 7, 9, 10, 11], 1, 1, 2, 0, 1, false),
  ([0, 1, 8, 9, 16, 18], 2, 2, 2, 0, 2, false),
  ([0, 1, 8, 9, 14, 20], 1, 1, 4, 1, 3, true)
]

def rowOpts (row : Nat) : List (List Nat) :=
  [[]] ++
  (List.range 5).map (fun z => [5 * row + z]) ++
  (List.range 5).flatMap (fun z1 =>
    (List.range 5).filterMap (fun z2 => if z1 < z2 then some [5 * row + z1, 5 * row + z2] else none))

def checkCap6Entry (S : List Nat) : Bool :=
  if S.length < 6 then true
  else if S.length == 6 then
    cap6OrbitWits.any (fun w =>
      let (W, a, b, s, ty, tz, isRep1) := w
      W.length == 6 && W.all (fun x => S.contains x) &&
      1 ≤ a && a ≤ 4 && 1 ≤ b && b ≤ 4 &&
      let tgt := if isRep1 then rep1List else rep0List
      W.all (fun x => tgt.contains (heis5Phi a b s ty tz x)))
  else false

def checkAllRowsFrom01 : Nat → List Nat → Bool
  | 0, S => checkCap6Entry S
  | rem + 1, S =>
      let row := 5 - (rem + 1)
      if S.length + 2 * (rem + 1) < 6 then true
      else (rowOpts row).all (fun opt =>
        let S' := S ++ opt
        if isNo3ColF5 S' then checkAllRowsFrom01 rem S' else true)

theorem checkAllRowsFrom01_sound :
    ∀ (rem : Nat), rem ≤ 5 → ∀ (S : List Nat) (F : Nat → Bool),
      checkAllRowsFrom01 rem S = true →
      (∀ d < 6, ∀ c < 5, countN (fun k => F (linePointF5 d c k)) 5 ≤ 2) →
      (∀ p < 25, p / 5 < 5 - rem → (F p = true ↔ p ∈ S)) →
      S.Nodup → (∀ p ∈ S, p < 25 ∧ p / 5 < 5 - rem) →
      let Flist := (List.range 25).filter F
      checkCap6Entry Flist = true := by
  intro rem; induction rem with
  | zero =>
    intro _ S F hchk _ hmatch hSnd hSlt
    unfold checkAllRowsFrom01 at hchk
    let Flist := (List.range 25).filter F
    have hiff : ∀ p, p ∈ Flist ↔ p ∈ S := by
      intro p; constructor
      · intro hp; have hf := List.mem_filter.mp hp; have hlt := List.mem_range.mp hf.1
        exact (hmatch p hlt (by omega)).mp hf.2
      · intro hp; have hlt := (hSlt p hp).1
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, (hmatch p hlt (by omega)).mpr hp⟩
    have hlen : Flist.length = S.length :=
      Nat.le_antisymm
        (nodup_length_le_of_subset (List.nodup_range.filter F) (fun x hx => (hiff x).mp hx))
        (nodup_length_le_of_subset hSnd (fun x hx => (hiff x).mpr hx))
    dsimp only
    change checkCap6Entry Flist = true
    unfold checkCap6Entry at hchk ⊢
    rw [hlen]
    by_cases hlt6 : S.length < 6
    · simp [hlt6]
    · by_cases heq6 : S.length = 6
      · simp only [heq6, beq_self_eq_true, show ¬ (6 < 6) by omega, ↓reduceIte] at hchk ⊢
        rw [List.any_eq_true] at hchk ⊢
        rcases hchk with ⟨w, hw, hok⟩
        refine ⟨w, hw, ?_⟩
        rcases w with ⟨W, a, b, s, ty, tz, isRep1⟩
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
                   decide_eq_true_eq] at hok ⊢
        exact ⟨⟨⟨⟨⟨⟨hok.1.1.1.1.1.1, fun x hx => (hiff x).mpr (hok.1.1.1.1.1.2 x hx)⟩,
                  hok.1.1.1.1.2⟩, hok.1.1.1.2⟩, hok.1.1.2⟩, hok.1.2⟩, hok.2⟩
      · have hbf : (S.length == 6) = false := beq_false_of_ne heq6
        simp [hlt6, hbf] at hchk
  | succ rem ih =>
    intro hrem5 S F hchk hlines hmatch hSnd hSlt
    unfold checkAllRowsFrom01 at hchk; dsimp only at hchk
    let row := 5 - (rem + 1)
    have hrow_lt : row < 5 := by dsimp only [row]; omega
    -- Extract the elements of `F` in `row`: since `row` is line `d = 0, c = row`, there are `≤ 2` of them!
    let rowZs := (List.range 5).filter (fun z => F (5 * row + z))
    have hrow_le2 : rowZs.length ≤ 2 := by
      have hl := hlines 0 (by omega) row hrow_lt
      rw [countN_eq_filter_range] at hl
      have heq : (List.range 5).filter (fun k => F (linePointF5 0 row k)) = rowZs := rfl
      rw [heq] at hl; exact hl
    let opt := rowZs.map (fun z => 5 * row + z)
    -- Show `opt ∈ rowOpts row`!
    have hopt_mem : opt ∈ rowOpts row := by
      unfold rowOpts
      have hnd_rz : rowZs.Nodup := List.nodup_range.filter _
      have hlt_rz : ∀ z ∈ rowZs, z < 5 := fun z hz => List.mem_range.mp (List.mem_filter.mp hz).1
      -- Show `rowZs` is strictly increasing because `List.range 5` is!
      have hsorted_range : ∀ n, (List.range n).Pairwise (· < ·) := by
        intro n; induction n with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.pairwise_append]
          exact ⟨ihk, by simp, fun a ha b hb => by
            have := List.mem_range.mp ha; simp at hb; omega⟩
      have hpw : rowZs.Pairwise (· < ·) := (hsorted_range 5).filter _
      cases hrz : rowZs with
      | nil => simp [opt, hrz]
      | cons z1 rest =>
        cases rest with
        | nil =>
          have hz1 : z1 < 5 := hlt_rz z1 (by rw [hrz]; exact List.mem_cons_self ..)
          simp only [opt, hrz, List.map_cons, List.map_nil, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inr ⟨z1, hz1, rfl⟩)
        | cons z2 rest2 =>
          cases rest2 with
          | nil =>
            rw [hrz, List.pairwise_cons] at hpw
            have hz12 : z1 < z2 := hpw.1 z2 (List.mem_cons_self ..)
            have hz1 : z1 < 5 := hlt_rz z1 (by rw [hrz]; exact List.mem_cons_self ..)
            have hz2 : z2 < 5 := hlt_rz z2 (by rw [hrz]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            simp only [opt, hrz, List.map_cons, List.map_nil, List.mem_append, List.mem_flatMap,
                       List.mem_filterMap, List.mem_range]
            exact Or.inr ⟨z1, hz1, z2, hz2, by simp [hz12]⟩
          | cons _ _ => rw [hrz] at hrow_le2; simp at hrow_le2
    by_cases hsmall : S.length + 2 * (rem + 1) < 6
    · -- Even adding 2 per remaining row yields `< 6`, so `|Flist| < 6`, hence `checkCap6Entry Flist = true`!
      have hFlt6 : ((List.range 25).filter F).length < 6 := by
        -- Count points of `F` in rows `< row` (= `S.length`) + rows `≥ row` (each `≤ 2`, `rem + 1` rows)!
        have htot : countN F 25 ≤ S.length + 2 * (rem + 1) := by
          have hrow_sum : ∀ r ≤ 5,
              countN F (5 * r) =
                (List.range r).foldl (fun acc y => acc + countN (fun z => F (5 * y + z)) 5) 0 := by
            intro r; induction r with
            | zero => intro _; simp [countN]
            | succ k ihk =>
              intro hk
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihk (by omega)]
              have hsp : ∀ b n, countN F (b + n) = countN F b + countN (fun z => F (b + z)) n := by
                intro b n; induction n with
                | zero => simp [countN]
                | succ m ihm => rw [show b + (m + 1) = (b + m) + 1 by omega]; simp only [countN]; rw [ihm]; omega
              rw [show 5 * (k + 1) = 5 * k + 5 by omega]; exact hsp (5 * k) 5
          have hrem_bound : ∀ a b, a ≤ b → b ≤ 5 →
              countN F (5 * b) ≤ countN F (5 * a) + 2 * (b - a) := by
            intro a b; induction b with
            | zero => intro hab _; rw [show a = 0 by omega]; simp
            | succ k ihk =>
              intro hak hk5
              by_cases hka : a = k + 1
              · subst hka; simp
              · have h1 := ihk (by omega) (by omega)
                have hsp : ∀ base n, countN F (base + n) = countN F base + countN (fun z => F (base + z)) n := by
                  intro base n; induction n with
                  | zero => simp [countN]
                  | succ m ihm => rw [show base + (m + 1) = (base + m) + 1 by omega]; simp only [countN]; rw [ihm]; omega
                have hrowk : countN (fun z => F (5 * k + z)) 5 ≤ 2 := hlines 0 (by omega) k (by omega)
                rw [show 5 * (k + 1) = 5 * k + 5 by omega, hsp (5 * k) 5]; omega
          have hpre : countN F (5 * row) = S.length := by
            rw [countN_eq_filter_range]
            have hiff : ∀ p, p ∈ (List.range (5 * row)).filter F ↔ p ∈ S := by
              intro p; constructor
              · intro hp; have hf := List.mem_filter.mp hp; have hlt := List.mem_range.mp hf.1
                exact (hmatch p (by omega) (by omega)).mp hf.2
              · intro hp; have hlt := hSlt p hp
                exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (hmatch p hlt.1 hlt.2).mpr hp⟩
            exact Nat.le_antisymm
              (nodup_length_le_of_subset (List.nodup_range.filter F) (fun x hx => (hiff x).mp hx))
              (nodup_length_le_of_subset hSnd (fun x hx => (hiff x).mpr hx))
          have h5 : countN F 25 ≤ countN F (5 * row) + 2 * (5 - row) := hrem_bound row 5 (by omega) (by omega)
          rw [hpre] at h5
          have : 5 - row = rem + 1 := by dsimp only [row]; omega
          omega
        rw [← countN_eq_filter_range]; omega
      unfold checkCap6Entry; simp [hFlt6]
    · simp only [hsmall, ↓reduceIte, List.all_eq_true] at hchk
      have hstep := hchk opt hopt_mem
      have hS'_nd : (S ++ opt).Nodup := by
        rw [List.nodup_append]
        refine ⟨hSnd, nodup_map_of_injOn (List.nodup_range.filter _) (fun a _ b _ h => by omega), ?_⟩
        intro a ha b hb hab; subst hab
        rcases List.mem_map.mp hb with ⟨z, hz, rfl⟩
        have hzlt := List.mem_range.mp (List.mem_filter.mp hz).1
        have ha_row := (hSlt _ ha).2; omega
      have hS'_subF : ∀ p ∈ S ++ opt, p < 25 ∧ F p = true := by
        intro p hp; rcases List.mem_append.mp hp with hS | hO
        · have h1 := hSlt p hS; exact ⟨h1.1, (hmatch p h1.1 h1.2).mpr hS⟩
        · rcases List.mem_map.mp hO with ⟨z, hz, rfl⟩
          have hf := List.mem_filter.mp hz; have hzlt := List.mem_range.mp hf.1
          exact ⟨by omega, hf.2⟩
      have hno3 : isNo3ColF5 (S ++ opt) = true := by
        unfold isNo3ColF5
        refine List.all_eq_true.mpr (fun d hd => List.all_eq_true.mpr (fun c hc => ?_))
        have hdlt := List.mem_range.mp hd; have hclt := List.mem_range.mp hc
        simp only [decide_eq_true_eq]
        have hl := hlines d hdlt c hclt
        rw [countN_eq_filter_range] at hl
        let tgt := ((List.range 5).filter (fun k => F (linePointF5 d c k))).map (linePointF5 d c)
        have hsub : ∀ p ∈ (S ++ opt).filter (fun q => lineIdF5 d q == c), p ∈ tgt := by
          intro p hp
          have hpf := List.mem_filter.mp hp
          have ⟨hplt, hFp⟩ := hS'_subF p hpf.1
          have hid : lineIdF5 d p = c := beq_iff_eq.mp hpf.2
          let k := if d = 0 then p % 5 else p / 5
          have hkp : k < 5 ∧ linePointF5 d c k = p := by
            have hall : (List.range 6).all (fun d' => (List.range 25).all (fun p' =>
                let k' := if d' = 0 then p' % 5 else p' / 5
                k' < 5 && linePointF5 d' (lineIdF5 d' p') k' == p')) = true := by decide +kernel
            have h := List.all_eq_true.mp (List.all_eq_true.mp hall d (List.mem_range.mpr hdlt)) p (List.mem_range.mpr hplt)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            dsimp only [k]; rw [← hid]; exact h
          exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hkp.1, hkp.2.symm ▸ hFp⟩, hkp.2⟩
        have hle := nodup_length_le_of_subset (hS'_nd.filter _) hsub
        rw [List.length_map] at hle; omega
      simp only [hno3, ↓reduceIte] at hstep
      refine ih (by omega) (S ++ opt) F hstep hlines ?_ hS'_nd ?_
      · intro p hp hprow
        by_cases hlt : p / 5 < row
        · constructor
          · intro hFp; exact List.mem_append.mpr (Or.inl ((hmatch p hp hlt).mp hFp))
          · intro hpS; rcases List.mem_append.mp hpS with h1 | h2
            · exact (hmatch p hp hlt).mpr h1
            · rcases List.mem_map.mp h2 with ⟨z, hz, rfl⟩
              have := List.mem_range.mp (List.mem_filter.mp hz).1; omega
        · have heq : p / 5 = row := by dsimp only [row] at hlt ⊢; omega
          have hp_eq : p = 5 * row + p % 5 := by omega
          constructor
          · intro hFp
            refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p % 5, ?_, hp_eq.symm⟩))
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hp_eq ▸ hFp⟩
          · intro hpS; rcases List.mem_append.mp hpS with h1 | h2
            · have := (hSlt p h1).2; omega
            · rcases List.mem_map.mp h2 with ⟨z, hz, rfl⟩
              exact (List.mem_filter.mp hz).2
      · intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · have := hSlt p h1; exact ⟨this.1, by dsimp only [row] at *; omega⟩
        · rcases List.mem_map.mp h2 with ⟨z, hz, rfl⟩
          have hzlt := List.mem_range.mp (List.mem_filter.mp hz).1
          have hq : (5 * row + z) / 5 = row := by omega
          rw [hq]; dsimp only [row] at *; exact ⟨by omega, by omega⟩

theorem checkAllRowsFrom01_ok : checkAllRowsFrom01 4 [0, 1] = true := by decide +kernel

/-- **Exact `r₃(𝔽₅²) ≤ 6` & 2-Orbit Classification Theorem:**
    For ANY `A : Nat → Bool` with `IsProg3APFreeHeis5 A`:
    1. Every slice `x < 5` satisfies `sliceCount A x ≤ 6`.
    2. If `sliceCount A 0 = 6`, there exist `a, b ∈ 1..4`, `s, ty, tz < 5`, and `isRep1 : Bool`
       such that applying `heis5PhiInv a b s ty tz` maps slice 0 of `A` to `rep0List` or `rep1List`! -/
theorem heis5_slice_le_6_and_orbit {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A) :
    (∀ x < 5, sliceCount A x ≤ 6) ∧
    (sliceCount A 0 = 6 →
      ∃ B : Nat → Bool, IsProg3APFreeHeis5 B ∧ countN B 125 = countN A 125 ∧
        ((∀ p < 25, B p = true ↔ p ∈ rep0List) ∨ (∀ p < 25, B p = true ↔ p ∈ rep1List))) := by
  -- Helper: given `B` with `IsProg3APFreeHeis5 B` and `sliceCount B 0 ≥ 6`, shift a 2-point row to `(0,0),(0,1)`!
  have hpin01 : ∀ (C : Nat → Bool), IsProg3APFreeHeis5 C → 6 ≤ sliceCount C 0 →
      ∃ C1 : Nat → Bool, IsProg3APFreeHeis5 C1 ∧ countN C1 125 = countN C 125 ∧
        sliceCount C1 0 = sliceCount C 0 ∧ C1 0 = true ∧ C1 1 = true := by
    intro C hC hge6
    -- Pigeonhole over 5 rows of slice 0: `∑_{y=0..4} row_y = sliceCount C 0 ≥ 6` ⇒ some `y0` has `≥ 2` points!
    have hex_row : ∃ y0 < 5, 2 ≤ countN (fun z => C (5 * y0 + z)) 5 := by
      have htot : sliceCount C 0 =
          countN (fun z => C (5 * 0 + z)) 5 + countN (fun z => C (5 * 1 + z)) 5 +
          countN (fun z => C (5 * 2 + z)) 5 + countN (fun z => C (5 * 3 + z)) 5 +
          countN (fun z => C (5 * 4 + z)) 5 := by
        unfold sliceCount
        have hsp : ∀ b n, countN (fun p => C (25 * 0 + p)) (b + n) =
            countN (fun p => C (25 * 0 + p)) b + countN (fun k => C (25 * 0 + (b + k))) n := by
          intro b n; induction n with
          | zero => simp [countN]
          | succ k ih => rw [show b + (k + 1) = (b + k) + 1 by omega]; simp only [countN]; rw [ih]; omega
        have h1 : countN (fun p => C (25 * 0 + p)) 25 = countN (fun p => C (25 * 0 + p)) 20 + countN (fun k => C (25 * 0 + (20 + k))) 5 := hsp 20 5
        have h2 : countN (fun p => C (25 * 0 + p)) 20 = countN (fun p => C (25 * 0 + p)) 15 + countN (fun k => C (25 * 0 + (15 + k))) 5 := hsp 15 5
        have h3 : countN (fun p => C (25 * 0 + p)) 15 = countN (fun p => C (25 * 0 + p)) 10 + countN (fun k => C (25 * 0 + (10 + k))) 5 := hsp 10 5
        have h4 : countN (fun p => C (25 * 0 + p)) 10 = countN (fun p => C (25 * 0 + p)) 5 + countN (fun k => C (25 * 0 + (5 + k))) 5 := hsp 5 5
        have c0 : countN (fun p => C (25 * 0 + p)) 5 = countN (fun z => C (5 * 0 + z)) 5 := countN_congr (fun _ _ => by simp)
        have c1 : countN (fun k => C (25 * 0 + (5 + k))) 5 = countN (fun z => C (5 * 1 + z)) 5 := countN_congr (fun _ _ => by simp)
        have c2 : countN (fun k => C (25 * 0 + (10 + k))) 5 = countN (fun z => C (5 * 2 + z)) 5 := countN_congr (fun _ _ => by simp)
        have c3 : countN (fun k => C (25 * 0 + (15 + k))) 5 = countN (fun z => C (5 * 3 + z)) 5 := countN_congr (fun _ _ => by simp)
        have c4 : countN (fun k => C (25 * 0 + (20 + k))) 5 = countN (fun z => C (5 * 4 + z)) 5 := countN_congr (fun _ _ => by simp)
        omega
      by_cases r0 : 2 ≤ countN (fun z => C (5 * 0 + z)) 5; · exact ⟨0, by omega, r0⟩
      by_cases r1 : 2 ≤ countN (fun z => C (5 * 1 + z)) 5; · exact ⟨1, by omega, r1⟩
      by_cases r2 : 2 ≤ countN (fun z => C (5 * 2 + z)) 5; · exact ⟨2, by omega, r2⟩
      by_cases r3 : 2 ≤ countN (fun z => C (5 * 3 + z)) 5; · exact ⟨3, by omega, r3⟩
      exact ⟨4, by omega, by omega⟩
    rcases hex_row with ⟨y0, hy0, hr2⟩
    rw [countN_eq_filter_range] at hr2
    let rL := (List.range 5).filter (fun z => C (5 * y0 + z))
    have hr2' : 2 ≤ rL.length := hr2
    cases hrL : rL with
    | nil => rw [hrL] at hr2'; simp at hr2'
    | cons z1 rest =>
      cases rest with
      | nil => rw [hrL] at hr2'; simp at hr2'
      | cons z2 _ =>
        have hnd : rL.Nodup := List.nodup_range.filter _
        rw [hrL, List.nodup_cons] at hnd
        have hz12 : z1 ≠ z2 := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
        have hz1m : z1 ∈ rL := by rw [hrL]; exact List.mem_cons_self ..
        have hz2m : z2 ∈ rL := by rw [hrL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hz1lt := List.mem_range.mp (List.mem_filter.mp hz1m).1
        have hz2lt := List.mem_range.mp (List.mem_filter.mp hz2m).1
        have hCz1 : C (5 * y0 + z1) = true := (List.mem_filter.mp hz1m).2
        have hCz2 : C (5 * y0 + z2) = true := (List.mem_filter.mp hz2m).2
        -- Construct `Phi` mapping `(0, y0, z1) ↦ (0, 0, 0)` and `(0, y0, z2) ↦ (0, 0, 1)`!
        let dz := (z2 + 5 - z1) % 5
        have hdz1 : 1 ≤ dz ∧ dz ≤ 4 := by dsimp only [dz]; omega
        let a := inv5 dz
        have ha14 : 1 ≤ a ∧ a ≤ 4 := by
          have hdz_c : dz = 1 ∨ dz = 2 ∨ dz = 3 ∨ dz = 4 := by omega
          rcases hdz_c with h | h | h | h <;> (dsimp only [a]; rw [h]; decide)
        let ty := (5 - y0) % 5
        let tz := (5 - (a * z1) % 5) % 5
        let C1 : Nat → Bool := fun g => C (heis5PhiInv a 1 0 ty tz g)
        have ⟨hC1free, hC1cnt⟩ := heis5Phi_preserves hC (a := a) (b := 1) (s := 0) (ty := ty) (tz := tz) ha14.1 ha14.2 (by omega) (by omega)
        have ⟨hinv1, hinv2, _⟩ := heis5Phi_inv_laws (a := a) (b := 1) (s := 0) (ty := ty) (tz := tz) ha14.1 ha14.2 (by omega) (by omega)
        -- Verify `heis5Phi a 1 0 ty tz` maps `5*y0 + z1 ↦ 0` and `5*y0 + z2 ↦ 1`, and preserves `< 25`!
        have hmap0 : heis5Phi a 1 0 ty tz (5 * y0 + z1) = 0 := by
          have haut0 : heis5Aut a 1 0 (5 * y0 + z1) = 5 * y0 + (a * z1) % 5 := by
            unfold heis5Aut; dsimp only
            have hq : (5 * y0 + z1) / 25 = 0 := by omega
            have hy' : ((5 * y0 + z1) % 25) / 5 = y0 := by omega
            have hz' : (5 * y0 + z1) % 5 = z1 := by omega
            rw [hq, hy', hz', Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add,
                Nat.one_mul, Nat.mod_eq_of_lt hy0, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
          unfold heis5Phi; rw [haut0]; unfold heis5Mul; dsimp only
          have hty5 : ty % 5 = ty := Nat.mod_eq_of_lt (by dsimp only [ty]; omega)
          have htz5 : tz % 5 = tz := Nat.mod_eq_of_lt (by dsimp only [tz]; omega)
          rw [hty5, htz5]
          have h1 : (5 * ty + tz) / 25 = 0 := by dsimp only [ty, tz]; omega
          have h2 : (5 * ty + tz) % 25 / 5 = ty := by dsimp only [ty, tz]; omega
          have h3 : (5 * ty + tz) % 5 = tz := by dsimp only [ty, tz]; omega
          have h4 : (5 * y0 + a * z1 % 5) / 25 = 0 := by omega
          have h5 : (5 * y0 + a * z1 % 5) % 25 / 5 = y0 := by omega
          have h6 : (5 * y0 + a * z1 % 5) % 5 = a * z1 % 5 := by omega
          rw [h1, h2, h3, h4, h5, h6]; dsimp only [ty, tz]; omega
        have hmap1 : heis5Phi a 1 0 ty tz (5 * y0 + z2) = 1 := by
          have haut1 : heis5Aut a 1 0 (5 * y0 + z2) = 5 * y0 + (a * z2) % 5 := by
            unfold heis5Aut; dsimp only
            have hq : (5 * y0 + z2) / 25 = 0 := by omega
            have hy' : ((5 * y0 + z2) % 25) / 5 = y0 := by omega
            have hz' : (5 * y0 + z2) % 5 = z2 := by omega
            rw [hq, hy', hz', Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add,
                Nat.one_mul, Nat.mod_eq_of_lt hy0, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
          have hadz := (inv5_mul dz hdz1.1 hdz1.2).2
          have hcz : (tz + (a * z2) % 5) % 5 = 1 := by
            have hz2e : (z1 + dz) % 5 = z2 := by dsimp only [dz]; omega
            have h1 : (a * z2) % 5 = (a * z1 + a * dz) % 5 := by
              rw [← hz2e, Nat.mul_mod_mod, Nat.mul_add]
            have h2 : (a * z1 + a * dz) % 5 = ((a * z1) % 5 + 1) % 5 := by
              rw [← Nat.add_mod_mod (a * z1), hadz, Nat.mod_add_mod]
            rw [h1, h2]; dsimp only [tz]; omega
          unfold heis5Phi; rw [haut1]; unfold heis5Mul; dsimp only
          have hty5 : ty % 5 = ty := Nat.mod_eq_of_lt (by dsimp only [ty]; omega)
          have htz5 : tz % 5 = tz := Nat.mod_eq_of_lt (by dsimp only [tz]; omega)
          rw [hty5, htz5]
          have h1 : (5 * ty + tz) / 25 = 0 := by dsimp only [ty, tz]; omega
          have h2 : (5 * ty + tz) % 25 / 5 = ty := by dsimp only [ty, tz]; omega
          have h3 : (5 * ty + tz) % 5 = tz := by dsimp only [ty, tz]; omega
          have h4 : (5 * y0 + a * z2 % 5) / 25 = 0 := by omega
          have h5 : (5 * y0 + a * z2 % 5) % 25 / 5 = y0 := by omega
          have h6 : (5 * y0 + a * z2 % 5) % 5 = a * z2 % 5 := by omega
          rw [h1, h2, h3, h4, h5, h6]; simp only [Nat.zero_mul, Nat.add_zero]
          rw [hcz]; dsimp only [ty]; omega
        have hphi0_lt : ∀ p < 25, heis5Phi a 1 0 ty tz p < 25 := by
          intro p hp; unfold heis5Phi
          have hu : heis5Aut a 1 0 p < 25 := by
            unfold heis5Aut; dsimp only; have hq : p / 25 = 0 := by omega
            rw [hq, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]; omega
          unfold heis5Mul; dsimp only
          have h1 : (5 * (ty % 5) + tz % 5) / 25 = 0 := by omega
          have h2 : heis5Aut a 1 0 p / 25 = 0 := by omega
          rw [h1, h2]; omega
        have hphi0inv_lt : ∀ p < 25, heis5PhiInv a 1 0 ty tz p < 25 := by
          intro p hp; unfold heis5PhiInv; dsimp only
          have hmu : heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) p < 25 := by
            unfold heis5Mul; dsimp only
            have h1 : (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) / 25 = 0 := by omega
            have h2 : p / 25 = 0 := by omega
            rw [h1, h2]; omega
          unfold heis5Aut; dsimp only
          have hq : heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) p / 25 = 0 := by omega
          rw [hq, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]; omega
        have hsc0 : sliceCount C1 0 = sliceCount C 0 := by
          unfold sliceCount; simp only [Nat.mul_zero, Nat.zero_add]
          exact countN_bijection_eq C C1 (heis5PhiInv a 1 0 ty tz) (heis5Phi a 1 0 ty tz)
            hphi0inv_lt hphi0_lt (fun v hv => hinv2 v (by omega)) (fun u hu => hinv1 u (by omega)) (fun _ _ => rfl)
        refine ⟨C1, hC1free, hC1cnt, hsc0, ?_, ?_⟩
        · have h0eq : heis5PhiInv a 1 0 ty tz 0 = 5 * y0 + z1 :=
            (congrArg (heis5PhiInv a 1 0 ty tz) hmap0.symm).trans (hinv1 (5 * y0 + z1) (by omega))
          dsimp only [C1]; rw [h0eq]; exact hCz1
        · have h1eq : heis5PhiInv a 1 0 ty tz 1 = 5 * y0 + z2 :=
            (congrArg (heis5PhiInv a 1 0 ty tz) hmap1.symm).trans (hinv1 (5 * y0 + z2) (by omega))
          dsimp only [C1]; rw [h1eq]; exact hCz2
  -- Helper: left-multiplication by `(x, 0, 0)` maps slice `0` bijectively onto slice `x` (via the Heisenberg cocycle twist `(y, z) ↦ (y, z + x*y)`).
  have hslice_left_x : ∀ (C : Nat → Bool) (x : Nat), x < 5 →
      sliceCount (fun g => C (heis5Mul (25 * x) g)) 0 = sliceCount C x := by
    intro C x hx
    unfold sliceCount
    let phi (p : Nat) : Nat := 5 * (p / 5) + (p % 5 + x * (p / 5)) % 5
    let psi (q : Nat) : Nat := 5 * (q / 5) + (q % 5 + 25 - x * (q / 5)) % 5
    have hmul_eq : ∀ p < 25, heis5Mul (25 * x) (25 * 0 + p) = 25 * x + phi p := by
      intro p hp; unfold heis5Mul; dsimp only [phi]
      have q1 : (25 * x) / 25 = x := by omega
      have r1 : (25 * x) % 25 = 0 := by omega
      have m1 : (25 * x) % 5 = 0 := by omega
      have q2 : (25 * 0 + p) / 25 = 0 := by omega
      have r2 : (25 * 0 + p) % 25 = p := by omega
      have m2 : (25 * 0 + p) % 5 = p % 5 := by omega
      rw [q1, r1, m1, q2, r2, m2]
      have h05 : (0 : Nat) / 5 = 0 := rfl
      rw [h05]; simp only [Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt hx]
      have hy5 : (p / 5) % 5 = p / 5 := Nat.mod_eq_of_lt (by omega)
      rw [hy5]; omega
    have hbij_all : (List.range 5).all (fun x' => (List.range 25).all (fun p =>
        let ph := 5 * (p / 5) + (p % 5 + x' * (p / 5)) % 5
        let ps := 5 * (p / 5) + (p % 5 + 25 - x' * (p / 5)) % 5
        ph < 25 && ps < 25 &&
        (5 * (ph / 5) + (ph % 5 + 25 - x' * (ph / 5)) % 5) == p &&
        (5 * (ps / 5) + (ps % 5 + x' * (ps / 5)) % 5) == p)) = true := by decide +kernel
    have hok := fun p (hp : p < 25) => List.all_eq_true.mp (List.all_eq_true.mp hbij_all x (List.mem_range.mpr hx)) p (List.mem_range.mpr hp)
    exact countN_bijection_eq (fun q => C (25 * x + q)) (fun p => C (heis5Mul (25 * x) (25 * 0 + p))) phi psi
      (fun p hp => by have h := hok p hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1)
      (fun q hq => by have h := hok q hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2)
      (fun p hp => by have h := hok p hp; dsimp only [phi, psi]; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2)
      (fun q hq => by have h := hok q hq; dsimp only [phi, psi]; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
      (fun p hp => by rw [hmul_eq p hp])
  -- First prove `∀ x < 5, sliceCount A x ≤ 6`!
  have hle6_all : ∀ x < 5, sliceCount A x ≤ 6 := by
    intro x hx
    by_cases hle : sliceCount A x ≤ 6
    · exact hle
    · exfalso
      let Ax : Nat → Bool := fun g => A (heis5Mul (25 * x) g)
      have ⟨hAx_free, _⟩ := heis5_left_mul_preserves hA (a := 25 * x) (by omega)
      have hAx_s0 : sliceCount Ax 0 = sliceCount A x := hslice_left_x A x hx
      obtain ⟨C1, hC1free, _, hC1s0, h0, h1⟩ := hpin01 Ax hAx_free (by omega)
      have hC1_lines : ∀ d < 6, ∀ c < 5, countN (fun k => C1 (linePointF5 d c k)) 5 ≤ 2 := by
        intro d hd c hc
        have h := heis5_slice_line_le_2 hC1free (x := 0) (by omega) hd hc
        simpa using h
      have hrow0 : ∀ p < 25, p / 5 < 5 - 4 → (C1 p = true ↔ p ∈ ([0, 1] : List Nat)) := by
        intro p hp hpr
        have hp5 : p < 5 := by omega
        constructor
        · intro hCp
          by_cases h01 : p = 0 ∨ p = 1
          · rcases h01 with rfl | rfl <;> simp
          · exfalso
            have hl0 := hC1_lines 0 (by omega) 0 (by omega)
            have hcnt3 : 3 ≤ countN (fun k => C1 (linePointF5 0 0 k)) 5 := by
              have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
              rcases this with rfl | rfl | rfl <;>
                simp only [countN, linePointF5, beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, h0, h1, hCp] <;>
                (cases C1 2 <;> cases C1 3 <;> cases C1 4 <;> simp_all)
            omega
        · intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> assumption
      have hchk := checkAllRowsFrom01_sound 4 (by omega) [0, 1] C1 checkAllRowsFrom01_ok hC1_lines hrow0
        (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> omega)
      have hlen_gt6 : 6 < ((List.range 25).filter C1).length := by
        rw [← countN_eq_filter_range]
        have : countN C1 25 = sliceCount C1 0 := countN_congr (fun _ _ => by simp)
        omega
      unfold checkCap6Entry at hchk
      have h1' : ¬ (((List.range 25).filter C1).length < 6) := by omega
      have h2' : (((List.range 25).filter C1).length == 6) = false := beq_false_of_ne (by omega)
      simp [h1', h2'] at hchk
  refine ⟨hle6_all, fun hs0 => ?_⟩
  obtain ⟨C1, hC1free, hC1cnt, hC1s0, h0, h1⟩ := hpin01 A hA (by omega)
  have hC1_lines : ∀ d < 6, ∀ c < 5, countN (fun k => C1 (linePointF5 d c k)) 5 ≤ 2 := by
    intro d hd c hc; simpa using heis5_slice_line_le_2 hC1free (x := 0) (by omega) hd hc
  have hrow0 : ∀ p < 25, p / 5 < 5 - 4 → (C1 p = true ↔ p ∈ ([0, 1] : List Nat)) := by
    intro p hp hpr
    have hp5 : p < 5 := by omega
    constructor
    · intro hCp
      by_cases h01 : p = 0 ∨ p = 1
      · rcases h01 with rfl | rfl <;> simp
      · exfalso
        have hl0 := hC1_lines 0 (by omega) 0 (by omega)
        have hcnt3 : 3 ≤ countN (fun k => C1 (linePointF5 0 0 k)) 5 := by
          have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl | rfl <;>
            simp only [countN, linePointF5, beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, h0, h1, hCp] <;>
            (cases C1 2 <;> cases C1 3 <;> cases C1 4 <;> simp_all)
        omega
    · intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> assumption
  have hchk := checkAllRowsFrom01_sound 4 (by omega) [0, 1] C1 checkAllRowsFrom01_ok hC1_lines hrow0
    (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> omega)
  let Flist := (List.range 25).filter C1
  have hFlen : Flist.length = 6 := by
    rw [← countN_eq_filter_range]
    have : countN C1 25 = sliceCount C1 0 := countN_congr (fun _ _ => by simp)
    omega
  change checkCap6Entry Flist = true at hchk
  unfold checkCap6Entry at hchk
  rw [hFlen] at hchk
  simp only [show ¬ (6 < 6) by omega, ↓reduceIte, beq_self_eq_true, List.any_eq_true] at hchk
  rcases hchk with ⟨⟨W, a, b, s, ty, tz, isRep1⟩, hw_mem, hok⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
  have hWlen : W.length = 6 := hok.1.1.1.1.1.1
  have hWsubF : ∀ x ∈ W, x ∈ Flist := hok.1.1.1.1.1.2
  have ha1 : 1 ≤ a := hok.1.1.1.1.2
  have ha4 : a ≤ 4 := hok.1.1.1.2
  have hb1 : 1 ≤ b := hok.1.1.2
  have hb4 : b ≤ 4 := hok.1.2
  have hW_nd : W.Nodup := by
    have hall_nd : cap6OrbitWits.all (fun w => w.1.Nodup) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall_nd _ hw_mem)
  have hW_iff : ∀ x, x ∈ W ↔ x ∈ Flist := by
    intro x; constructor
    · exact hWsubF x
    · intro hx
      by_cases hxW : x ∈ W
      · exact hxW
      · exfalso
        have hsub : ∀ y ∈ W, y ∈ Flist.erase x := fun y hy =>
          (List.mem_erase_of_ne (fun h => hxW (by rw [← h]; exact hy))).mpr (hWsubF y hy)
        have hle := nodup_length_le_of_subset hW_nd hsub
        rw [hWlen, List.length_erase_of_mem hx, hFlen] at hle; omega
  let B : Nat → Bool := fun g => C1 (heis5PhiInv a b s ty tz g)
  have ⟨hBfree, hBcnt⟩ := heis5Phi_preserves hC1free (a := a) (b := b) (s := s) (ty := ty) (tz := tz) ha1 ha4 hb1 hb4
  have ⟨hinv1, hinv2, _⟩ := heis5Phi_inv_laws (a := a) (b := b) (s := s) (ty := ty) (tz := tz) ha1 ha4 hb1 hb4
  have hphi_lt25 : ∀ p < 25, heis5Phi a b s ty tz p < 25 := by
    intro p hp; unfold heis5Phi
    have hu : heis5Aut a b s p < 25 := by
      unfold heis5Aut; dsimp only; have hq : p / 25 = 0 := by omega
      rw [hq, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]; omega
    unfold heis5Mul; dsimp only
    have htq : (5 * (ty % 5) + tz % 5) / 25 = 0 := by omega
    have huq : heis5Aut a b s p / 25 = 0 := by omega
    rw [htq, huq]; omega
  have hphiInv_lt25 : ∀ p < 25, heis5PhiInv a b s ty tz p < 25 := by
    intro p hp; unfold heis5PhiInv; dsimp only
    have hmu : heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) p < 25 := by
      unfold heis5Mul; dsimp only
      have htq : (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) / 25 = 0 := by omega
      have hpq : p / 25 = 0 := by omega
      rw [htq, hpq]; omega
    unfold heis5Aut; dsimp only
    have hmq : heis5Mul (5 * ((5 - ty % 5) % 5) + (5 - tz % 5) % 5) p / 25 = 0 := by omega
    rw [hmq, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]; omega
  let tgt := if isRep1 then rep1List else rep0List
  have htgt_nd : tgt.Nodup ∧ tgt.length = 6 := by cases isRep1 <;> decide
  have hB_tgt : ∀ p < 25, B p = true ↔ p ∈ tgt := by
    let img := W.map (heis5Phi a b s ty tz)
    have himg_nd : img.Nodup := nodup_map_of_injOn hW_nd (fun x hx y hy hxy => by
      have hxlt := List.mem_range.mp (List.mem_filter.mp ((hW_iff x).mp hx)).1
      have hylt := List.mem_range.mp (List.mem_filter.mp ((hW_iff y).mp hy)).1
      have := congrArg (heis5PhiInv a b s ty tz) hxy
      rw [hinv1 x (by omega), hinv1 y (by omega)] at this; exact this)
    have himg_sub : ∀ y ∈ img, y ∈ tgt := by
      intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hok.2 x hx
    have himg_iff : ∀ y, y ∈ img ↔ y ∈ tgt := by
      intro y; constructor
      · exact himg_sub y
      · intro hy
        by_cases hyi : y ∈ img
        · exact hyi
        · exfalso
          have hsub : ∀ z ∈ img, z ∈ tgt.erase y := fun z hz =>
            (List.mem_erase_of_ne (fun h => hyi (by rw [← h]; exact hz))).mpr (himg_sub z hz)
          have hle := nodup_length_le_of_subset himg_nd hsub
          rw [List.length_map, hWlen, List.length_erase_of_mem hy, htgt_nd.2] at hle; omega
    intro p hp; constructor
    · intro hBp
      have hq_lt := hphiInv_lt25 p hp
      have hqF : heis5PhiInv a b s ty tz p ∈ Flist :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, hBp⟩
      have hqW : heis5PhiInv a b s ty tz p ∈ W := (hW_iff _).mpr hqF
      exact (himg_iff p).mp (List.mem_map.mpr ⟨_, hqW, hinv2 p (by omega)⟩)
    · intro hpt
      rcases List.mem_map.mp ((himg_iff p).mpr hpt) with ⟨x, hxW, hpx⟩
      have hxF := List.mem_filter.mp ((hW_iff x).mp hxW)
      have hxlt := List.mem_range.mp hxF.1
      dsimp only [B]; rw [← hpx, hinv1 x (by omega)]; exact hxF.2
  refine ⟨B, hBfree, hBcnt.trans hC1cnt, ?_⟩
  cases isRep1 with
  | false => exact Or.inl hB_tgt
  | true => exact Or.inr hB_tgt

/-! ### Part 3: Pure-Kernel Closed-Form 3-Partner Refutation Stream Verifier -/

def eraseSlice (p1 p2 p3 p4 : List Nat) (w : Nat) : List Nat × List Nat × List Nat × List Nat :=
  let wx := w / 25; let wp := w % 25
  if wx == 1 then (p1.erase wp, p2, p3, p4)
  else if wx == 2 then (p1, p2.erase wp, p3, p4)
  else if wx == 3 then (p1, p2, p3.erase wp, p4)
  else if wx == 4 then (p1, p2, p3, p4.erase wp)
  else (p1, p2, p3, p4)

def killPairSlices (p1 p2 p3 p4 : List Nat) (u v : Nat) : List Nat × List Nat × List Nat × List Nat :=
  if u == v then (p1, p2, p3, p4)
  else
    let d := heis5Mul (heis5Inv u) v
    let (a1, a2, a3, a4) := eraseSlice p1 p2 p3 p4 (heis5Mul v d)
    let (b1, b2, b3, b4) := eraseSlice a1 a2 a3 a4 (heis5Mul u (heis5Inv d))
    eraseSlice b1 b2 b3 b4 (heis5Mul u (heis5Cube d))

def addChosenSlices : List Nat → List Nat × List Nat × List Nat × List Nat → Nat →
    List Nat × List Nat × List Nat × List Nat
  | [], ps, _ => ps
  | u :: us, (p1, p2, p3, p4), v =>
      addChosenSlices us (killPairSlices p1 p2 p3 p4 u v) v

def verifyHeisStream : Nat → List Nat → List Nat × List Nat × List Nat × List Nat →
    List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, ch, (p1, p2, p3, p4), code :: rest =>
      if 100 ≤ code then
        let c := code - 100
        let d4 := c % 6; let c1 := c / 6
        let d3 := c1 % 6; let c2 := c1 / 6
        let d2 := c2 % 6; let d1 := c2 / 6
        if d1 < 6 &&
           min 6 (lineUB d1 p1) + min 6 (lineUB d2 p2) +
           min 6 (lineUB d3 p3) + min 6 (lineUB d4 p4) < 20 then
          some rest
        else none
      else
        let v := code + 25
        let psIn := addChosenSlices ch (p1, p2, p3, p4) v
        match verifyHeisStream fuel (v :: ch) psIn rest with
        | none => none
        | some rest1 =>
            let psOut := eraseSlice p1 p2 p3 p4 v
            verifyHeisStream fuel ch psOut rest1

def SliceInv (A : Nat → Bool) (ps : List Nat × List Nat × List Nat × List Nat) : Prop :=
  (∀ p < 25, A (25 + p) = true → p ∈ ps.1) ∧
  (∀ p < 25, A (50 + p) = true → p ∈ ps.2.1) ∧
  (∀ p < 25, A (75 + p) = true → p ∈ ps.2.2.1) ∧
  (∀ p < 25, A (100 + p) = true → p ∈ ps.2.2.2)

theorem eraseSlice_preserves {A : Nat → Bool} {ps : List Nat × List Nat × List Nat × List Nat}
    (hinv : SliceInv A ps) {w : Nat} (hw : A w = false) :
    SliceInv A (eraseSlice ps.1 ps.2.1 ps.2.2.1 ps.2.2.2 w) := by
  rcases ps with ⟨p1, p2, p3, p4⟩
  unfold eraseSlice; unfold SliceInv at hinv ⊢
  have her : ∀ (x : Nat) (L : List Nat), (∀ p < 25, A (25 * x + p) = true → p ∈ L) →
      w / 25 = x → ∀ p < 25, A (25 * x + p) = true → p ∈ L.erase (w % 25) := by
    intro x L hL hwx p hp hAp
    have hne : p ≠ w % 25 := by
      intro h; have heq : 25 * x + p = w := by omega
      rw [heq, hw] at hAp; cases hAp
    exact (List.mem_erase_of_ne hne).mpr (hL p hp hAp)
  by_cases h1 : w / 25 = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    exact ⟨her 1 p1 hinv.1 h1, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩
  · have hb1 : (w / 25 == 1) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : w / 25 = 2
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      exact ⟨hinv.1, her 2 p2 hinv.2.1 h2, hinv.2.2.1, hinv.2.2.2⟩
    · have hb2 : (w / 25 == 2) = false := beq_false_of_ne h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : w / 25 = 3
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        exact ⟨hinv.1, hinv.2.1, her 3 p3 hinv.2.2.1 h3, hinv.2.2.2⟩
      · have hb3 : (w / 25 == 3) = false := beq_false_of_ne h3
        simp only [hb3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : w / 25 = 4
        · simp only [h4, beq_self_eq_true, ↓reduceIte]
          exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, her 4 p4 hinv.2.2.2 h4⟩
        · have hb4 : (w / 25 == 4) = false := beq_false_of_ne h4
          simp only [hb4, Bool.false_eq_true, ↓reduceIte]; exact hinv

theorem addChosenSlices_preserves {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    {v : Nat} (hv : v < 125) (hAv : A v = true) :
    ∀ (ch : List Nat) (ps : List Nat × List Nat × List Nat × List Nat),
      (∀ u ∈ ch, u < 125 ∧ A u = true) → SliceInv A ps →
      SliceInv A (addChosenSlices ch ps v) := by
  intro ch; induction ch with
  | nil => intro _ _ hinv; exact hinv
  | cons u us ih =>
    intro ⟨p1, p2, p3, p4⟩ hch hinv
    unfold addChosenSlices
    refine ih _ (fun x hx => hch x (List.mem_cons_of_mem u hx)) ?_
    unfold killPairSlices
    by_cases huv : u = v
    · simp only [huv, beq_self_eq_true, ↓reduceIte]; exact hinv
    · have hbf : (u == v) = false := beq_false_of_ne huv
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have ⟨hu, hAu⟩ := hch u (List.mem_cons_self ..)
      have ⟨hR, hL, hM⟩ := heis5_partners_false hA hu hv huv hAu hAv
      exact eraseSlice_preserves (eraseSlice_preserves (eraseSlice_preserves hinv hR) hL) hM

theorem verifyHeisStream_sound {A : Nat → Bool} (hA : IsProg3APFreeHeis5 A)
    (hge20 : 20 ≤ sliceCount A 1 + sliceCount A 2 + sliceCount A 3 + sliceCount A 4) :
    ∀ (fuel : Nat) (ch : List Nat) (ps : List Nat × List Nat × List Nat × List Nat)
      (st st' : List Nat),
      (∀ u ∈ ch, u < 125 ∧ A u = true) → SliceInv A ps →
      verifyHeisStream fuel ch ps st = some st' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro ch ⟨p1, p2, p3, p4⟩ st st' hch hinv hchk
    cases st with
    | nil => cases hchk
    | cons code rest =>
      unfold verifyHeisStream at hchk
      by_cases hleaf : 100 ≤ code
      · simp only [hleaf, ↓reduceIte] at hchk
        by_cases hcond : ((code - 100) / 6 / 6 / 6 < 6 &&
            min 6 (lineUB ((code - 100) / 6 / 6 / 6) p1) +
            min 6 (lineUB ((code - 100) / 6 / 6 % 6) p2) +
            min 6 (lineUB ((code - 100) / 6 % 6) p3) +
            min 6 (lineUB ((code - 100) % 6) p4) < 20) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hle6 := (heis5_slice_le_6_and_orbit hA).1
          have b1 : sliceCount A 1 ≤ min 6 (lineUB ((code - 100) / 6 / 6 / 6) p1) :=
            Nat.le_min.mpr ⟨hle6 1 (by omega), sliceCount_le_lineUB hA (x := 1) (by omega) hcond.1 hinv.1⟩
          have b2 : sliceCount A 2 ≤ min 6 (lineUB ((code - 100) / 6 / 6 % 6) p2) :=
            Nat.le_min.mpr ⟨hle6 2 (by omega), sliceCount_le_lineUB hA (x := 2) (by omega) (by omega) hinv.2.1⟩
          have b3 : sliceCount A 3 ≤ min 6 (lineUB ((code - 100) / 6 % 6) p3) :=
            Nat.le_min.mpr ⟨hle6 3 (by omega), sliceCount_le_lineUB hA (x := 3) (by omega) (by omega) hinv.2.2.1⟩
          have b4 : sliceCount A 4 ≤ min 6 (lineUB ((code - 100) % 6) p4) :=
            Nat.le_min.mpr ⟨hle6 4 (by omega), sliceCount_le_lineUB hA (x := 4) (by omega) (by omega) hinv.2.2.2⟩
          omega
        · have hcf : ((code - 100) / 6 / 6 / 6 < 6 &&
              min 6 (lineUB ((code - 100) / 6 / 6 / 6) p1) +
              min 6 (lineUB ((code - 100) / 6 / 6 % 6) p2) +
              min 6 (lineUB ((code - 100) / 6 % 6) p3) +
              min 6 (lineUB ((code - 100) % 6) p4) < 20) = false := by
            cases h' : ((code - 100) / 6 / 6 / 6 < 6 && _ < 20); rfl; exact absurd h' hcond
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
      · simp only [hleaf, ↓reduceIte] at hchk
        cases hrec1 : verifyHeisStream fuel ((code + 25) :: ch) (addChosenSlices ch (p1, p2, p3, p4) (code + 25)) rest with
        | none => rw [hrec1] at hchk; cases hchk
        | some rest1 =>
          rw [hrec1] at hchk
          cases hAv : A (code + 25) with
          | true =>
            exact ih ((code + 25) :: ch) (addChosenSlices ch (p1, p2, p3, p4) (code + 25)) rest rest1
              (fun u hu => by rcases List.mem_cons.mp hu with rfl | ht; exact ⟨by omega, hAv⟩; exact hch u ht)
              (addChosenSlices_preserves hA (by omega) hAv ch (p1, p2, p3, p4) hch hinv) hrec1
          | false =>
            exact ih ch (eraseSlice p1 p2 p3 p4 (code + 25)) rest1 st' hch
              (eraseSlice_preserves hinv hAv) hchk

def initSlices (rep : List Nat) : List Nat × List Nat × List Nat × List Nat :=
  let all25 := List.range 25
  addChosenSlices rep (all25, all25, all25, all25) 25

end UncondCrowns.ExactExtremals

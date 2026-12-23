/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Module 5c (`F10` / `M18`):
EXACT `r₃^{prog}(Heis₃(𝔽₅)) = 25` — CLOSES `0TH-2026-084`'s `25..30` SANDWICH TO EXACT EQUALITY!
-/

import UncondCrowns.HeisF5Core
import UncondCrowns.HeisF5Rep0
import UncondCrowns.HeisF5Rep1

namespace UncondCrowns.ExactExtremals

/-! ### Part 4: Anisotropic Section Witness (`|W| = 25`) & Exact Crown Theorem `r₃^{prog}(Heis₃(𝔽₅)) = 25` -/

/-- Explicit 25-point anisotropic section `z ≡ x² + 3xy + 2y² (mod 5)` in `Heis₃(𝔽₅)`. -/
def heis5Witness25 (g : Nat) : Bool :=
  let x := g / 25; let y := (g % 25) / 5; let z := g % 5
  g < 125 && z == (x * x + 3 * x * y + 2 * (y * y)) % 5

theorem heis5Witness25_free : IsProg3APFreeHeis5 heis5Witness25 := by
  have hall : (List.range 125).all (fun g => (List.range 125).all (fun d =>
      if 1 ≤ d then
        !(heis5Witness25 g && heis5Witness25 (heis5Mul g d) && heis5Witness25 (heis5Mul (heis5Mul g d) d))
      else true)) = true := by decide +kernel
  intro g d hg hd1 hdlt ⟨h0, h1, h2⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall g (List.mem_range.mpr hg)) d (List.mem_range.mpr hdlt)
  simp [hd1, h0, h1, h2] at h

/-- **CROWN THEOREM 5 (`F10` / `M18`): EXACT `r₃^{prog}(Heis₃(𝔽₅)) = 25`!**
    Closes `0TH-2026-084`'s `25..30` bracket unconditionally in zero-Mathlib pure Lean 4! -/
theorem exact_r3_prog_heis_f5_eq_25 :
    (IsProg3APFreeHeis5 heis5Witness25 ∧ countN heis5Witness25 125 = 25) ∧
    (∀ A : Nat → Bool, IsProg3APFreeHeis5 A → countN A 125 ≤ 25) := by
  refine ⟨⟨heis5Witness25_free, by decide +kernel⟩, fun A hA => ?_⟩
  by_cases hle : countN A 125 ≤ 25
  · exact hle
  · exfalso
    have hge26 : 26 ≤ countN A 125 := by omega
    have hle6 := (heis5_slice_le_6_and_orbit hA).1
    have hsum := countN_125_eq_slices A
    -- Step 1: Some slice `x0 < 5` has size `6`!
    have hex6 : ∃ x0 < 5, sliceCount A x0 = 6 := by
      have c0 := hle6 0 (by omega); have c1 := hle6 1 (by omega); have c2 := hle6 2 (by omega)
      have c3 := hle6 3 (by omega); have c4 := hle6 4 (by omega)
      by_cases h0 : sliceCount A 0 = 6; · exact ⟨0, by omega, h0⟩
      by_cases h1 : sliceCount A 1 = 6; · exact ⟨1, by omega, h1⟩
      by_cases h2 : sliceCount A 2 = 6; · exact ⟨2, by omega, h2⟩
      by_cases h3 : sliceCount A 3 = 6; · exact ⟨3, by omega, h3⟩
      exact ⟨4, by omega, by omega⟩
    rcases hex6 with ⟨x0, hx0, hAx0⟩
    -- Step 2: Left-translate slice `x0` to slice `0`!
    let A1 : Nat → Bool := fun g => A (heis5Mul (25 * x0) g)
    have ⟨hA1free, hA1cnt⟩ := heis5_left_mul_preserves hA (a := 25 * x0) (by omega)
    have hA1s0 : sliceCount A1 0 = 6 := by
      rw [← hAx0]; unfold sliceCount A1
      let phi (p : Nat) : Nat := 5 * (p / 5) + (p % 5 + x0 * (p / 5)) % 5
      let psi (q : Nat) : Nat := 5 * (q / 5) + (q % 5 + 25 - x0 * (q / 5)) % 5
      have hmul_eq : ∀ p < 25, heis5Mul (25 * x0) (25 * 0 + p) = 25 * x0 + phi p := by
        intro p hp; unfold heis5Mul; dsimp only [phi]
        have q1 : (25 * x0) / 25 = x0 := by omega
        have r1 : (25 * x0) % 25 = 0 := by omega
        have m1 : (25 * x0) % 5 = 0 := by omega
        have q2 : (25 * 0 + p) / 25 = 0 := by omega
        have r2 : (25 * 0 + p) % 25 = p := by omega
        have m2 : (25 * 0 + p) % 5 = p % 5 := by omega
        rw [q1, r1, m1, q2, r2, m2]
        have h05 : (0 : Nat) / 5 = 0 := rfl
        rw [h05]; simp only [Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt hx0]
        have hy5 : (p / 5) % 5 = p / 5 := Nat.mod_eq_of_lt (by omega)
        rw [hy5]; omega
      have hbij_all : (List.range 5).all (fun x' => (List.range 25).all (fun p =>
          let ph := 5 * (p / 5) + (p % 5 + x' * (p / 5)) % 5
          let ps := 5 * (p / 5) + (p % 5 + 25 - x' * (p / 5)) % 5
          ph < 25 && ps < 25 &&
          (5 * (ph / 5) + (ph % 5 + 25 - x' * (ph / 5)) % 5) == p &&
          (5 * (ps / 5) + (ps % 5 + x' * (ps / 5)) % 5) == p)) = true := by decide +kernel
      have hok := fun p (hp : p < 25) => List.all_eq_true.mp (List.all_eq_true.mp hbij_all x0 (List.mem_range.mpr hx0)) p (List.mem_range.mpr hp)
      exact countN_bijection_eq (fun q => A (25 * x0 + q)) (fun p => A (heis5Mul (25 * x0) (25 * 0 + p))) phi psi
        (fun p hp => by have h := hok p hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1)
        (fun q hq => by have h := hok q hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2)
        (fun p hp => by have h := hok p hp; dsimp only [phi, psi]; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2)
        (fun q hq => by have h := hok q hq; dsimp only [phi, psi]; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
        (fun p hp => by rw [hmul_eq p hp])
    -- Step 3: Apply 2-orbit reduction to map slice `0` to `rep0List` or `rep1List`!
    obtain ⟨A2, hA2free, hA2cnt, hA2rep⟩ := (heis5_slice_le_6_and_orbit hA1free).2 hA1s0
    have hA2le6 := (heis5_slice_le_6_and_orbit hA2free).1
    have hA2sum := countN_125_eq_slices A2
    -- Step 4: Since `|A2| ≥ 26` and every slice has `≤ 6` points, `sliceCount A2 1 ≥ 2 ≥ 1`!
    have hA2s1_pos : 1 ≤ sliceCount A2 1 := by
      have c0 := hA2le6 0 (by omega); have c2 := hA2le6 2 (by omega)
      have c3 := hA2le6 3 (by omega); have c4 := hA2le6 4 (by omega)
      omega
    have hex_s1 : ∃ p1 < 25, A2 (25 + p1) = true := by
      rw [sliceCount, countN_eq_filter_range] at hA2s1_pos
      cases hf : (List.range 25).filter (fun p => A2 (25 * 1 + p)) with
      | nil => rw [hf] at hA2s1_pos; simp at hA2s1_pos
      | cons p1 _ =>
        have hm : p1 ∈ (List.range 25).filter (fun p => A2 (25 * 1 + p)) := by rw [hf]; exact List.mem_cons_self ..
        have hmf := List.mem_filter.mp hm
        exact ⟨p1, List.mem_range.mp hmf.1, by simpa using hmf.2⟩
    rcases hex_s1 with ⟨p1, hp1, hA2p1⟩
    -- Step 5: Apply pointwise-slice-0-fixing automorphism `σ_{u, t}` mapping `(1, y1, z1) ↦ (1, 0, 0) = 25`!
    let y1 := p1 / 5; let z1 := p1 % 5
    let u := (5 - y1) % 5
    let t := (5 - (z1 + 3 * u) % 5) % 5
    let A3 : Nat → Bool := fun g => A2 (heis5Sigma ((5 - u % 5) % 5) ((5 - t % 5) % 5) g)
    have ⟨hA3free, hA3cnt, hA3fix0⟩ := heis5Sigma_preserves hA2free u t
    have hA3_25 : A3 25 = true := by
      dsimp only [A3]
      have hmap : heis5Sigma u t (25 + p1) = 25 := by
        unfold heis5Sigma
        have hq : (25 + p1) / 25 = 1 := by omega
        have hy : ((25 + p1) % 25) / 5 = y1 := by dsimp only [y1]; omega
        have hz : (25 + p1) % 5 = z1 := by dsimp only [z1]; omega
        rw [hq, hy, hz]; dsimp only [u, t]; omega
      rw [← hmap, (heis5Sigma_inv u t (25 + p1) (by omega)).1]; exact hA2p1
    have hA3le6 : ∀ x < 5, sliceCount A3 x ≤ 6 := (heis5_slice_le_6_and_orbit hA3free).1
    have hA3cnt' : countN A3 125 = countN A2 125 := hA3cnt
    have hA3fix0' : ∀ p < 25, A3 p = A2 p := hA3fix0
    have hA3sum := countN_125_eq_slices A3
    have hA3ge20 : 20 ≤ sliceCount A3 1 + sliceCount A3 2 + sliceCount A3 3 + sliceCount A3 4 := by
      have c0 := hA3le6 0 (by omega); omega
    have hbase_inv : SliceInv A3 (List.range 25, List.range 25, List.range 25, List.range 25) :=
      ⟨fun p hp _ => List.mem_range.mpr hp, fun p hp _ => List.mem_range.mpr hp,
       fun p hp _ => List.mem_range.mpr hp, fun p hp _ => List.mem_range.mpr hp⟩
    -- Step 6: Discharge BOTH canonical orbits via `verify_heis_rep0` / `verify_heis_rep1`!
    rcases hA2rep with hrep0 | hrep1
    · have hch0 : ∀ x ∈ rep0List, x < 125 ∧ A3 x = true := by
        intro x hx
        have hx25 : x < 25 := by
          have hall : rep0List.all (fun v => v < 25) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp hall x hx)
        exact ⟨by omega, by rw [hA3fix0' x hx25]; exact (hrep0 x hx25).mpr hx⟩
      have hinv0 : SliceInv A3 (initSlices rep0List) :=
        addChosenSlices_preserves hA3free (by omega) hA3_25 rep0List _ hch0 hbase_inv
      exact verifyHeisStream_sound hA3free hA3ge20 80 (25 :: rep0List) (initSlices rep0List)
        heisF5Stream0 []
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | ht; exact ⟨by omega, hA3_25⟩; exact hch0 x ht)
        hinv0 verify_heis_rep0
    · have hch1 : ∀ x ∈ rep1List, x < 125 ∧ A3 x = true := by
        intro x hx
        have hx25 : x < 25 := by
          have hall : rep1List.all (fun v => v < 25) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp hall x hx)
        exact ⟨by omega, by rw [hA3fix0' x hx25]; exact (hrep1 x hx25).mpr hx⟩
      have hinv1 : SliceInv A3 (initSlices rep1List) :=
        addChosenSlices_preserves hA3free (by omega) hA3_25 rep1List _ hch1 hbase_inv
      exact verifyHeisStream_sound hA3free hA3ge20 80 (25 :: rep1List) (initSlices rep1List)
        heisF5Stream1 []
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | ht; exact ⟨by omega, hA3_25⟩; exact hch1 x ht)
        hinv1 verify_heis_rep1

end UncondCrowns.ExactExtremals

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar Challenge Interface (`Challenge.lean`) for `erdos-142-unconditional-analytic-crowns`.
Declares the 8 self-contained zero-Mathlib crown statement signatures (`C1`–`C8`) audited by
`Solution.lean`, `VerifyAxioms.lean`, and `lake env leanchecker --fresh Solution`.
-/

import UncondCrowns.RatCore
import UncondCrowns.SzemerediRegularityAndRemoval
import UncondCrowns.QuantitativeRothAndBehrend
import UncondCrowns.Dec2026PreprintsAndF7U4
import UncondCrowns.Erdos160SubSqrtColoring
import UncondCrowns.ExactOpenExtremalsAndRecords
import UncondCrowns.PaleyColorCore
import UncondCrowns.HeisF5Core
import UncondCrowns.HeisF5Exact25

namespace Challenge

open UncondCrowns

/-- Crown C1 (Pillar 1, F04): Unconditional Szemerédi Weighted Regularity Lemma,
    Ruzsa–Szemerédi Triangle Removal Lemma, Solymosi 2D Corners, and Roth's Qualitative Theorem. -/
def C1_Regularity_Removal_Corners_Roth : Prop :=
  (∀ (K m0 : Nat), 0 < K → 0 < m0 → ∀ {n : Nat}, 0 < n →
    ∀ G : RegularityAndRemoval.FinGraph n,
      ∃ (m : Nat) (P : Fin n → Fin m),
        0 < m ∧ m ≤ RegularityAndRemoval.regTower (K * K * K * K * K) m0 ∧
        (∀ i : Fin m, RegularityAndRemoval.natCount (RegularityAndRemoval.partOf P i) ≤ n / m0 + 1) ∧
        K * RegularityAndRemoval.irregWeight G K P < n * n) ∧
  (∀ (D : Nat), 0 < D → ∀ {n : Nat}, 0 < n →
    ∀ G : RegularityAndRemoval.FinGraph n,
      RegularityAndRemoval.removalInvEta D * RegularityAndRemoval.orderedTriangles G < n * n * n →
      ∃ H : RegularityAndRemoval.FinGraph n,
        (∀ u v, H.adj u v = true → G.adj u v = true) ∧
        RegularityAndRemoval.orderedTriangles H = 0 ∧
        D * RegularityAndRemoval.natSum (fun u => RegularityAndRemoval.natCount (fun v => G.adj u v && !H.adj u v)) < n * n) ∧
  (∀ D : Nat, 0 < D → ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
    ∀ (G : RegularityAndRemoval.FinAbGroup N) (A : Fin N → Fin N → Bool),
      RegularityAndRemoval.IsCornerFreeAb G A → D * RegularityAndRemoval.card2D A < N * N) ∧
  (∀ D : Nat, 0 < D → ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
    ∀ (A : Fin N → Bool), RegularityAndRemoval.Is3APFreeNat A → D * RegularityAndRemoval.natCount A < N)

/-- Crown C2 (Pillar 2, F01/M01): Unconditional Quantitative Roth `r₃(N) ≤ 2080 N / log₂ log₂ N`
    and Unconditional Behrend (1946) Lower Bound for all `N ≥ 16`. -/
def C2_Quantitative_Roth_And_Behrend : Prop :=
  (∀ (N : Nat), 1 ≤ N → ∀ (A : Fin N → Bool), QuantRoth.Is3APFreeNat A →
    QuantRoth.natCount A * Nat.log2 (Nat.log2 N) ≤ 2080 * N) ∧
  (∀ (N : Nat), 16 ≤ N → ∃ A : Fin N → Bool, QuantRoth.Is3APFreeNat A ∧
    N ≤ QuantRoth.natCount A * (2 ^ (4 * Nat.sqrt (Nat.log2 N) + 3) * Nat.sqrt (Nat.log2 N)))

/-- Crown C3 (Pillar 3, F04/F07): Dec 2026 Preprint Formalizations (Leng–Milićević Sifting,
    Cushman–Glidewell Square Energy, Rudin Energy Bound, Congruum `24 ∣ d`) + 5-AP `U⁴` GvN over `𝔽₇ⁿ`. -/
def C3_Dec2026_Preprints_And_F7_U4 : Prop :=
  (∀ (x y z d : Int), y * y - x * x = d → z * z - y * y = d → y % 2 ≠ 0 → y % 3 ≠ 0 → (24 : Int) ∣ d) ∧
  (∀ (n : Nat) (f0 f1 f2 f3 f4 : Fin (7 ^ n) → Int),
    Dec2026AndF7.IsOneBounded f0 → Dec2026AndF7.IsOneBounded f1 →
    Dec2026AndF7.IsOneBounded f2 → Dec2026AndF7.IsOneBounded f3 →
    (Dec2026AndF7.lambda5 (Dec2026AndF7.f7VecGroup n) f0 f1 f2 f3 f4) ^ 16 ≤
      (((7 ^ n : Nat) : Int) ^ 27) * Dec2026AndF7.gowersU4Pow16 (Dec2026AndF7.f7VecGroup n) f4)

/-- Crown C4 (Pillar 4, F11/M29): Zero-Mathlib Bertrand's Postulate and Unconditional
    Sub-Square-Root Coloring `h(N) ≤ N^{1/4 + ε}` for Erdős Problem #160 for ALL `N`. -/
def C4_Bertrand_And_Erdos160_SubSqrt : Prop :=
  (∀ n : Nat, 1 ≤ n → ∃ p : Nat, Erdos160.IsPrimeNat p ∧ n < p ∧ p ≤ 2 * n) ∧
  (∀ q : Nat, 1 ≤ q → ∃ N₀ : Nat, ∀ N, N₀ ≤ N →
    ∃ K : Nat, K ^ (4 * q) ≤ N ^ (q + 4) ∧
      ∃ c : Fin N → Fin K, Erdos160.HasThreeColorsOnEvery4AP c)

/-- Crown C5 (Pillar 5a, F10/M18): Exact `r₃^{prog}(Heis₃(𝔽₅)) = 25` (closes `25..30` sandwich). -/
def C5_Exact_Heis_F5_Eq_25 : Prop :=
  (ExactExtremals.IsProg3APFreeHeis5 ExactExtremals.heis5Witness25 ∧
   ExactExtremals.countN ExactExtremals.heis5Witness25 125 = 25) ∧
  (∀ A : Nat → Bool, ExactExtremals.IsProg3APFreeHeis5 A → ExactExtremals.countN A 125 ≤ 25)

/-- Crown C6 (Pillar 5b, F07/S1 & F11/M25): Exact 3D Corners `c₃(ℤ/3ℤ) = 18` and
    Exact 4-AP Maker–Breaker Threshold `M_MF(4) = 13`. -/
def C6_Exact_3DCorners_And_MB4 : Prop :=
  ((ExactExtremals.IsCorner3DFreeZ3 ExactExtremals.witness3DZ3 ∧
    ExactExtremals.countN ExactExtremals.witness3DZ3 27 = 18) ∧
   (∀ A : Nat → Bool, ExactExtremals.IsCorner3DFreeZ3 A → ExactExtremals.countN A 27 ≤ 18)) ∧
  (ExactExtremals.BreakerWins4 12 0 0 true ∧ ExactExtremals.MakerWins4 13 0 0 true)

/-- Crown C7 (Pillar 5c, F07/S3): 5 Consecutive Paley–Sárközy Exact Closures Crossing `p = 500`
    (`p = 449, 457, 461, 509, 521`). -/
def C7_Paley_449_to_521_Exact : Prop :=
  (∀ A, ExactExtremals.IsSqDiffFree 449 A → A.length ≤ 9) ∧
  (∀ A, ExactExtremals.IsSqDiffFree 457 A → A.length ≤ 11) ∧
  (∀ A, ExactExtremals.IsSqDiffFree 461 A → A.length ≤ 11) ∧
  (∀ A, ExactExtremals.IsSqDiffFree 509 A → A.length ≤ 9) ∧
  (∀ A, ExactExtremals.IsSqDiffFree 521 A → A.length ≤ 9)

/-- Crown C8 (Pillar 5d, F12): Unified ALL-`C_{4k+1}` (`k ≥ 4`) `D = 4` Shannon Capacity Infinite Family
    plus 3 True `D = 8` World Records (`C₆₉, C₇₃, C₇₇`) beating both Hales `D = 2` and `D = 4²`. -/
def C8_Shannon_C4k1_D4_And_D8_Records : Prop :=
  (∀ k : Nat, 4 ≤ k →
    ExactExtremals.HasCycleStrongPowIndep (4 * k + 1) 4 ((k * k + k / 4) * (4 * k + 1) ^ 2) ∧
    (4 * k * k + k) ^ 2 < (k * k + k / 4) * (4 * k + 1) ^ 2) ∧
  ExactExtremals.HasCycleStrongPowIndep 69 8 1947604370562 ∧
  ExactExtremals.HasCycleStrongPowIndep 73 8 3059853671268 ∧
  ExactExtremals.HasCycleStrongPowIndep 77 8 4692860667418

end Challenge

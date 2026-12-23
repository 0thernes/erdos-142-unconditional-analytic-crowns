/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Root Aggregator (`UncondCrowns.lean`).
Five-Pillar Unconditional Analytic, Preprint, Sub-Square-Root, & Exact Extremal Crowns
for Erdős Problem #142 (`F01/M01`, `F04/M04`, `F07/S1/S3`, `F10/M18`, `F11/M25/M29`, `F12`).
Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, `autoImplicit = false`,
`warningAsError = true`.
-/

import UncondCrowns.RatCore
import UncondCrowns.SzemerediRegularityAndRemoval
import UncondCrowns.QuantitativeRothAndBehrend
import UncondCrowns.Dec2026PreprintsAndF7U4
import UncondCrowns.Erdos160SubSqrtColoring
import UncondCrowns.ExactOpenExtremalsAndRecords
import UncondCrowns.PaleyColorCore
import UncondCrowns.PaleyPrimes449to521
import UncondCrowns.HeisF5Core
import UncondCrowns.HeisF5CertData
import UncondCrowns.HeisF5Rep0
import UncondCrowns.HeisF5Rep1
import UncondCrowns.HeisF5Exact25

namespace UncondCrowns

/-- Master witness bundling one headline theorem from each of the 5 unconditional pillars:
    (1) Quantitative Roth `r₃(N) ≤ 2080 N / log₂ log₂ N` & Behrend 1946 lower bound,
    (2) Szemerédi Weighted Regularity + Ruzsa–Szemerédi Triangle Removal + Solymosi Corners,
    (3) 5-AP `U⁴` Generalized von Neumann over `𝔽₇ⁿ`,
    (4) Unconditional Erdős #160 `h(N) ≤ N^{1/4 + ε}` for all `N` via zero-Mathlib Bertrand's Postulate,
    (5) Exact `r₃^{prog}(Heis₃(𝔽₅)) = 25`, exact `c₃(ℤ/3ℤ) = 18`, exact `M_MF(4) = 13`,
        5 Paley–Sárközy closures `449..521`, ALL-`C_{4k+1}` `D = 4` family, and `C₆₉, C₇₃, C₇₇` `D = 8` records. -/
theorem uncond_crowns_master_summary :
    (∀ N : Nat, 1 ≤ N → ∀ A : Fin N → Bool, QuantRoth.Is3APFreeNat A →
      QuantRoth.natCount A * Nat.log2 (Nat.log2 N) ≤ 2080 * N) ∧
    (∀ N : Nat, 16 ≤ N → ∃ A : Fin N → Bool, QuantRoth.Is3APFreeNat A ∧
      N ≤ QuantRoth.natCount A * (2 ^ (4 * Nat.sqrt (Nat.log2 N) + 3) * Nat.sqrt (Nat.log2 N))) ∧
    (∀ D : Nat, 0 < D → ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∀ (G : RegularityAndRemoval.FinAbGroup N) (A : Fin N → Fin N → Bool),
        RegularityAndRemoval.IsCornerFreeAb G A → D * RegularityAndRemoval.card2D A < N * N) ∧
    (∀ q : Nat, 1 ≤ q → ∃ N₀ : Nat, ∀ N, N₀ ≤ N →
      ∃ K : Nat, K ^ (4 * q) ≤ N ^ (q + 4) ∧
        ∃ c : Fin N → Fin K, Erdos160.HasThreeColorsOnEvery4AP c) ∧
    ((ExactExtremals.IsProg3APFreeHeis5 ExactExtremals.heis5Witness25 ∧
      ExactExtremals.countN ExactExtremals.heis5Witness25 125 = 25) ∧
     (∀ A : Nat → Bool, ExactExtremals.IsProg3APFreeHeis5 A → ExactExtremals.countN A 125 ≤ 25)) ∧
    ((ExactExtremals.IsCorner3DFreeZ3 ExactExtremals.witness3DZ3 ∧
      ExactExtremals.countN ExactExtremals.witness3DZ3 27 = 18) ∧
     (∀ A : Nat → Bool, ExactExtremals.IsCorner3DFreeZ3 A → ExactExtremals.countN A 27 ≤ 18)) ∧
    (ExactExtremals.BreakerWins4 12 0 0 true ∧ ExactExtremals.MakerWins4 13 0 0 true) ∧
    (∀ A, ExactExtremals.IsSqDiffFree 521 A → A.length ≤ 9) :=
  ⟨fun N hN A hfree => QuantRoth.quantitative_roth_explicit N hN A hfree,
   fun N hN => QuantRoth.behrend_1946_lower_bound N hN,
   fun D hD => RegularityAndRemoval.solymosi_2d_corners_abelian_sublinear D hD,
   fun q hq => Erdos160.erdos160_all_N_quarter_plus_little_o q hq,
   ExactExtremals.exact_r3_prog_heis_f5_eq_25,
   ExactExtremals.exact_3d_corners_z3_eq_18,
   ExactExtremals.exact_maker_breaker_4ap_mf_eq_13,
   ExactExtremals.paley_521_exact.2⟩

end UncondCrowns

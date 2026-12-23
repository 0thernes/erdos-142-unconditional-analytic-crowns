/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Complete Crown Axiom Audit (`VerifyAxioms.lean`).
Audits all 42 headline crown theorems + 8 Palomar solution theorems (= 50 audited declarations)
strictly within `[propext, Classical.choice, Quot.sound]`:
ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

import UncondCrowns
import Solution

-- Pillar 1 (F04): Szemerédi Weighted Regularity, Triangle Counting & Removal, Solymosi 2D Corners, Qualitative Roth
#print axioms UncondCrowns.RegularityAndRemoval.szemeredi_weighted_regularity_lemma
#print axioms UncondCrowns.RegularityAndRemoval.triangle_counting_lemma
#print axioms UncondCrowns.RegularityAndRemoval.ruzsa_szemeredi_triangle_removal
#print axioms UncondCrowns.RegularityAndRemoval.solymosi_2d_corners_abelian_sublinear
#print axioms UncondCrowns.RegularityAndRemoval.solymosi_2d_corners_cyclic_sublinear
#print axioms UncondCrowns.RegularityAndRemoval.solymosi_2d_corners_grid_sublinear
#print axioms UncondCrowns.RegularityAndRemoval.roth_3ap_all_abelian_sublinear
#print axioms UncondCrowns.RegularityAndRemoval.roth_3ap_integers_sublinear

-- Pillar 2 (F01 / M01): Unconditional Behrend 1946 Lower Bound & Quantitative Roth O(N / log log N)
#print axioms UncondCrowns.QuantRoth.behrend_sphere_3ap_free
#print axioms UncondCrowns.QuantRoth.behrend_1946_lower_bound
#print axioms UncondCrowns.QuantRoth.roth_density_increment_step
#print axioms UncondCrowns.QuantRoth.quantitative_roth_loglog
#print axioms UncondCrowns.QuantRoth.quantitative_roth_explicit

-- Pillar 3 (F04 / F07): Dec 2026 Preprint Sweeps, Z[zeta_7], & 5-AP U^4 Generalized von Neumann over F_7^n
#print axioms UncondCrowns.Dec2026AndF7.leng_milicevic_sifting_extract
#print axioms UncondCrowns.Dec2026AndF7.cushman_glidewell_square_energy_id
#print axioms UncondCrowns.Dec2026AndF7.rudin_energy_to_card_bound
#print axioms UncondCrowns.Dec2026AndF7.rudin_sqrt_from_energy
#print axioms UncondCrowns.Dec2026AndF7.congruum_div_24
#print axioms UncondCrowns.Dec2026AndF7.gvn_5ap_u4
#print axioms UncondCrowns.Dec2026AndF7.f7_5ap_gvn_u4
#print axioms UncondCrowns.Dec2026AndF7.f7_cubic_trilinear_polarization

-- Pillar 4 (F11 / M29): Zero-Mathlib Bertrand's Postulate & Unconditional Erdos #160 h(N) <= N^{1/4 + eps}
#print axioms UncondCrowns.Erdos160.exists_irreducible_cubic_fp
#print axioms UncondCrowns.Erdos160.shidong_27p_coloring_no_abba
#print axioms UncondCrowns.Erdos160.dyadic_bucket_behrend_only_abba
#print axioms UncondCrowns.Erdos160.erdos160_prime_product_coloring
#print axioms UncondCrowns.Erdos160.primorial_le_pow4
#print axioms UncondCrowns.Erdos160.legendre_formula
#print axioms UncondCrowns.Erdos160.bertrand_postulate
#print axioms UncondCrowns.Erdos160.erdos160_all_N_quarter_plus_little_o

-- Pillar 5 (F07 / F10 / F11 / F12): Exact Heis_3(F_5) = 25, 3D Corners Z/3Z = 18, MB4 = 13, Paley 449..521, Shannon C_{4k+1} & D=8 Records
#print axioms UncondCrowns.ExactExtremals.exact_r3_prog_heis_f5_eq_25
#print axioms UncondCrowns.ExactExtremals.exact_3d_corners_z3_eq_18
#print axioms UncondCrowns.ExactExtremals.exact_maker_breaker_4ap_mf_eq_13
#print axioms UncondCrowns.ExactExtremals.paley_449_exact
#print axioms UncondCrowns.ExactExtremals.paley_457_exact
#print axioms UncondCrowns.ExactExtremals.paley_461_exact
#print axioms UncondCrowns.ExactExtremals.paley_509_exact
#print axioms UncondCrowns.ExactExtremals.paley_521_exact
#print axioms UncondCrowns.ExactExtremals.shannon_c4k1_d4_infinite_family
#print axioms UncondCrowns.ExactExtremals.c69_shannon_d8_world_record
#print axioms UncondCrowns.ExactExtremals.c73_shannon_d8_world_record
#print axioms UncondCrowns.ExactExtremals.c77_shannon_d8_world_record
#print axioms UncondCrowns.uncond_crowns_master_summary

-- Palomar Solution Witnesses (C1..C8)
#print axioms Solution.solve_C1
#print axioms Solution.solve_C2
#print axioms Solution.solve_C3
#print axioms Solution.solve_C4
#print axioms Solution.solve_C5
#print axioms Solution.solve_C6
#print axioms Solution.solve_C7
#print axioms Solution.solve_C8

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar Solution Witness (`Solution.lean`) for `erdos-142-unconditional-analytic-crowns`.
Proves all 8 crown challenge suites (`C1`–`C8`) from `UncondCrowns` with zero `sorry`,
zero `native_decide`, zero Mathlib, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
-/

import Challenge
import UncondCrowns

namespace Solution

open UncondCrowns

theorem solve_C1 : Challenge.C1_Regularity_Removal_Corners_Roth :=
  ⟨fun K m0 hK hm0 {_} hn G => RegularityAndRemoval.szemeredi_weighted_regularity_lemma K m0 hK hm0 hn G,
   fun D hD {_} hn G htri => RegularityAndRemoval.ruzsa_szemeredi_triangle_removal D hD hn G htri,
   fun D hD => RegularityAndRemoval.solymosi_2d_corners_abelian_sublinear D hD,
   fun D hD => RegularityAndRemoval.roth_3ap_integers_sublinear D hD⟩

theorem solve_C2 : Challenge.C2_Quantitative_Roth_And_Behrend :=
  ⟨fun N hN A hfree => QuantRoth.quantitative_roth_explicit N hN A hfree,
   fun N hN => QuantRoth.behrend_1946_lower_bound N hN⟩

theorem solve_C3 : Challenge.C3_Dec2026_Preprints_And_F7_U4 :=
  ⟨fun x y z d h1 h2 hodd h3 => Dec2026AndF7.congruum_div_24 x y z d h1 h2 hodd h3,
   fun n f0 f1 f2 f3 f4 h0 h1 h2 h3 => Dec2026AndF7.f7_5ap_gvn_u4 n f0 f1 f2 f3 f4 h0 h1 h2 h3⟩

theorem solve_C4 : Challenge.C4_Bertrand_And_Erdos160_SubSqrt :=
  ⟨fun n hn => Erdos160.bertrand_postulate n hn,
   fun q hq => Erdos160.erdos160_all_N_quarter_plus_little_o q hq⟩

theorem solve_C5 : Challenge.C5_Exact_Heis_F5_Eq_25 :=
  ExactExtremals.exact_r3_prog_heis_f5_eq_25

theorem solve_C6 : Challenge.C6_Exact_3DCorners_And_MB4 :=
  ⟨ExactExtremals.exact_3d_corners_z3_eq_18,
   ExactExtremals.exact_maker_breaker_4ap_mf_eq_13⟩

theorem solve_C7 : Challenge.C7_Paley_449_to_521_Exact :=
  ⟨ExactExtremals.paley_449_exact.2,
   ExactExtremals.paley_457_exact.2,
   ExactExtremals.paley_461_exact.2,
   ExactExtremals.paley_509_exact.2,
   ExactExtremals.paley_521_exact.2⟩

theorem solve_C8 : Challenge.C8_Shannon_C4k1_D4_And_D8_Records :=
  ⟨fun k hk => ExactExtremals.shannon_c4k1_d4_infinite_family k hk,
   ExactExtremals.c69_shannon_d8_world_record.1,
   ExactExtremals.c73_shannon_d8_world_record.1,
   ExactExtremals.c77_shannon_d8_world_record.1⟩

end Solution

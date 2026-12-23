# Unconditional Analytic, Preprint, Sub-Square-Root, and Exact Extremal Crowns for Erdős Problem #142

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Web:** [0thernes.art](https://0thernes.art) · **Contact:** `0_0@0thernes.art`  
**Toolchain:** `leanprover/lean4:v4.36.0` · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true`  
**Licenses:** Code [`Apache-2.0`](LICENSE) · Manuscripts & Docs [`CC-BY-4.0`](LICENSE-DOCS)  
**Epistemic Notice:** **Not peer reviewed. Erdős Problem #142 and Erdős Problem #160 remain OPEN.** All 50 audited headline declarations are machine-checked in zero-Mathlib Lean 4.36.0 (`0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms) and independently replayed by `leanchecker --fresh Solution`.

---

## Executive Summary — Five Zero-Mathlib Unconditional Pillars

This standalone repository contains **20 Lean 4.36.0 files** (**20,179 lines**, **528 theorems**, **639 definitions**, **1,167 total declarations**) built from first principles with **zero external Lean dependencies (zero Mathlib)** across six active Erdős #142 battlespace frontiers (`F01/M01`, `F04/M04`, `F07/S1/S3`, `F10/M18`, `F11/M25/M29`, `F12`):

1. **Pillar 1 (`F04`) — Unconditional Szemerédi Regularity, Triangle Removal, Solymosi 2D Corners & Qualitative Roth** ([`SzemerediRegularityAndRemoval.lean`](UncondCrowns/SzemerediRegularityAndRemoval.lean), 3,311 lines):
   - `szemeredi_weighted_regularity_lemma`: Explicit quintic tower bound $m \le \mathrm{regTower}(K^5, m_0)$ and weighted irregularity bound $K \cdot \mathrm{irregWeight}(G, K, P) < n^2$.
   - `triangle_counting_lemma` & `ruzsa_szemeredi_triangle_removal`: Complete zero-Mathlib proof of the Ruzsa–Szemerédi Triangle Removal Lemma.
   - `solymosi_2d_corners_abelian_sublinear`, `solymosi_2d_corners_cyclic_sublinear`, `solymosi_2d_corners_grid_sublinear`, `roth_3ap_all_abelian_sublinear`, and `roth_3ap_integers_sublinear`.
2. **Pillar 2 (`F01/M01`) — Unconditional Behrend (1946) Lower Bound & Quantitative Roth $O(N/\log\log N)$** ([`QuantitativeRothAndBehrend.lean`](UncondCrowns/QuantitativeRothAndBehrend.lean), 4,678 lines):
   - `behrend_1946_lower_bound`: For every $N \ge 16$, there exists a 3-AP-free $A \subseteq [0, N)$ satisfying $N \le |A| \cdot 2^{4\lfloor\sqrt{\log_2 N}\rfloor + 3}\lfloor\sqrt{\log_2 N}\rfloor$.
   - `roth_density_increment_step`, `quantitative_roth_loglog`, and `quantitative_roth_explicit`: Unconditional Fourier density increment over exact stereographic Gaussian-rational $2^k$-th roots of unity (`QGauss`) yielding $|A| \cdot \lfloor\log_2\lfloor\log_2 N\rfloor\rfloor \le 2080 N$ for all $N \ge 1$.
3. **Pillar 3 (`F04/F07`) — Dec 2026 Preprint Formalizations, $\mathbb{Z}[\zeta_7]$, & 5-AP $U^4$ Generalized von Neumann over $\mathbb{F}_7^n$** ([`Dec2026PreprintsAndF7U4.lean`](UncondCrowns/Dec2026PreprintsAndF7U4.lean), 1,659 lines):
   - `leng_milicevic_sifting_extract`, `cushman_glidewell_square_energy_id`, `rudin_energy_to_card_bound`, `rudin_sqrt_from_energy`, and `congruum_div_24` ($24 \mid d$ for non-trivial rational square 3-APs with $\gcd(y, 6) = 1$).
   - Exact cyclotomic ring `Zeta7` ($\mathbb{Z}[\zeta_7]$) with character orthogonality, general 5-AP $U^4$ Generalized von Neumann (`gvn_5ap_u4`) over any finite abelian group with invertible $2, 3$, specialization to $\mathbb{F}_7^n$ (`f7_5ap_gvn_u4`), and `f7_cubic_trilinear_polarization`.
4. **Pillar 4 (`F11/M29`) — Zero-Mathlib Bertrand's Postulate & Unconditional Erdős #160 Sub-Square-Root Coloring $h(N) \le N^{1/4+\varepsilon}$** ([`Erdos160SubSqrtColoring.lean`](UncondCrowns/Erdos160SubSqrtColoring.lean), 3,587 lines):
   - Complete zero-Mathlib formalization of Erdős's 1932 proof of Bertrand's Postulate (`primorial_le_pow4`, `legendre_formula`, `erdos_choose_padic_bounds`, `bertrand_postulate`).
   - `exists_irreducible_cubic_fp`, `shidong_27p_coloring_no_abba`, `dyadic_bucket_behrend_only_abba`, `erdos160_prime_product_coloring`, and **`erdos160_all_N_quarter_plus_little_o`**: $\forall q \ge 1, \exists N_0, \forall N \ge N_0, \exists K, K^{4q} \le N^{q+4}$ and a $K$-coloring of $[0, N)$ assigning at least 3 distinct colors to every non-trivial 4-AP.
5. **Pillar 5 (`F07/F10/F11/F12`) — Exact Open Extremals, 5 Consecutive Paley Closures Crossing $p=500$, & Shannon Capacity Crowns**:
   - **Exact $r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_5)) = 25$** ([`HeisF5Exact25.lean`](UncondCrowns/HeisF5Exact25.lean) + [`HeisF5Core.lean`](UncondCrowns/HeisF5Core.lean) + parallel [`HeisF5Rep0.lean`](UncondCrowns/HeisF5Rep0.lean)/[`HeisF5Rep1.lean`](UncondCrowns/HeisF5Rep1.lean)): Closes the $25 \le r_3^{\mathrm{prog}} \le 30$ bracket from `0TH-2026-084` to exact equality.
   - **Exact 3D Corners $c_3(\mathbb{Z}/3\mathbb{Z}) = 18$** (`exact_3d_corners_z3_eq_18`) and **Exact 4-AP Maker–Breaker $M_{\mathrm{MF}}(4) = 13$** (`exact_maker_breaker_4ap_mf_eq_13`) ([`ExactOpenExtremalsAndRecords.lean`](UncondCrowns/ExactOpenExtremalsAndRecords.lean), 2,494 lines).
   - **5 Consecutive Paley–Sárközy Exact Closures Crossing $p = 500$** ([`PaleyColorCore.lean`](UncondCrowns/PaleyColorCore.lean), [`PaleyPrimes449to461.lean`](UncondCrowns/PaleyPrimes449to461.lean), [`PaleyPrime509.lean`](UncondCrowns/PaleyPrime509.lean), [`PaleyPrime521.lean`](UncondCrowns/PaleyPrime521.lean)): $\alpha(P_{449}) = 9$, $\alpha(P_{457}) = 11$, $\alpha(P_{461}) = 11$, $\alpha(P_{509}) = 9$, $\alpha(P_{521}) = 9$.
   - **Unified ALL-$C_{4k+1}$ ($k \ge 4$) $D = 4$ Shannon Capacity Infinite Family** (`shannon_c4k1_d4_infinite_family`, $M = k^2 + \lfloor k/4 \rfloor$, covering all 4 residue classes mod 16 and strictly beating Hales $D=2$ squared) plus **3 True $D = 8$ World Records** (`c69_shannon_d8_world_record`, `c73_shannon_d8_world_record`, `c77_shannon_d8_world_record`).

---

## Architecture & Verification Stack

| Layer | File / Command | Result |
|---|---|---|
| Core Lean 4.36.0 Build | `lake build UncondCrowns Challenge Solution VerifyAxioms` | **0 errors, 0 warnings, 0 Mathlib, `autoImplicit = false`** |
| Palomar Interface | [`Challenge.lean`](Challenge.lean) (`C1`–`C8`) ↔ [`Solution.lean`](Solution.lean) ↔ [`comparator.json`](comparator.json) | **8 / 8 crowns discharged with zero `sorry`** |
| Axiom Audit | `lake env lean VerifyAxioms.lean` → [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt) | **50 / 50 declarations strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$** |
| Independent Kernel Replay | `lake env leanchecker --fresh Solution` & `lake env leanchecker UncondCrowns` | **Exit `0` (independent fresh replay)** |
| AST-Audited Zero-Float Oracle | `python3 scripts/verify_uncond_crowns.py --tamper-test` | **0 floats, 0 `ast.Div`, all 5 pillars + live false-theorem tamper rejection** |
| Manuscript | [`paper/main.tex`](paper/main.tex) → [`dist/Donahue_2026_erdos142_unconditional_analytic_crowns.pdf`](dist/Donahue_2026_erdos142_unconditional_analytic_crowns.pdf) | **AMS-LaTeX, 0 overfull hboxes, every page visually inspected** |

---

## Verbatim `#print axioms` Audit Receipt (`VerifyAxioms.lean`)

Every single audited declaration matches [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt) verbatim (checked in CI):

```text
'UncondCrowns.RegularityAndRemoval.szemeredi_weighted_regularity_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.RegularityAndRemoval.triangle_counting_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.RegularityAndRemoval.ruzsa_szemeredi_triangle_removal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.RegularityAndRemoval.solymosi_2d_corners_abelian_sublinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.RegularityAndRemoval.solymosi_2d_corners_cyclic_sublinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.RegularityAndRemoval.solymosi_2d_corners_grid_sublinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.RegularityAndRemoval.roth_3ap_all_abelian_sublinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.RegularityAndRemoval.roth_3ap_integers_sublinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.QuantRoth.behrend_sphere_3ap_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.QuantRoth.behrend_1946_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.QuantRoth.roth_density_increment_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.QuantRoth.quantitative_roth_loglog' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.QuantRoth.quantitative_roth_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.leng_milicevic_sifting_extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.cushman_glidewell_square_energy_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.Dec2026AndF7.rudin_energy_to_card_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.rudin_sqrt_from_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.congruum_div_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.gvn_5ap_u4' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.f7_5ap_gvn_u4' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Dec2026AndF7.f7_cubic_trilinear_polarization' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.exists_irreducible_cubic_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.shidong_27p_coloring_no_abba' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.dyadic_bucket_behrend_only_abba' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.erdos160_prime_product_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.primorial_le_pow4' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.legendre_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.bertrand_postulate' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.Erdos160.erdos160_all_N_quarter_plus_little_o' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.exact_r3_prog_heis_f5_eq_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.exact_3d_corners_z3_eq_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.exact_maker_breaker_4ap_mf_eq_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UncondCrowns.ExactExtremals.paley_449_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.paley_457_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.paley_461_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.paley_509_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.paley_521_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.shannon_c4k1_d4_infinite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.c69_shannon_d8_world_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.c73_shannon_d8_world_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.ExactExtremals.c77_shannon_d8_world_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'UncondCrowns.uncond_crowns_master_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Documentation & Provenance

- [`CLAIMS.md`](CLAIMS.md) — Complete claim ledger with epistemic classifications (`A`, `B`, `C`, `E`) and explicit non-claims.
- [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) — Line-by-line formal-to-mathematical fidelity table and anti-vacuity audit.
- [`LIMITATIONS.md`](LIMITATIONS.md) — Explicit verification boundaries, open-problem boundaries, and AI-assistance disclosure.
- [`REPLICATION.md`](REPLICATION.md) — Clean-room replay instructions for Lean 4.36.0, `leanchecker --fresh`, exact Python oracle, and AMS-LaTeX.
- [`CITATION.cff`](CITATION.cff) · [`formalization.yaml`](formalization.yaml) · [`comparator.json`](comparator.json) · [`CHECKSUMS.sha256`](CHECKSUMS.sha256).

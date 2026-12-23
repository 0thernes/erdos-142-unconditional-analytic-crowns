/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Heis₃(𝔽₅) Orbit-0 Refutation Certificate Verification (`HeisF5Rep0.lean`).
-/

import UncondCrowns.HeisF5Core
import UncondCrowns.HeisF5CertData

namespace UncondCrowns.ExactExtremals

theorem verify_heis_rep0 :
    verifyHeisStream 80 (25 :: rep0List) (initSlices rep0List) heisF5Stream0 = some [] := by
  decide +kernel

end UncondCrowns.ExactExtremals

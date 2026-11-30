import ZarankiewiczCore
import ZarankiewiczUpper
import ZarankiewiczZ23Cert

namespace Zarankiewicz.Z23Certs

open Zarankiewicz Zarankiewicz.Z23Cert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- Kernel-verified exact refutation: `Z(14, 13, 2, 3) ≤ 72`
(given `Z(13, 13, 2, 3) ≤ 68` and `Z(14, 12, 2, 3) ≤ 68`, forcing `rdeg ∈ [5..6]` and `cdeg ≥ 5` at 73 edges). -/
theorem z23_14_13_le_72 (hr : Z23UB 13 13 68) (hc : Z23UB 14 12 68) : Z23UB 14 13 72 :=
  z23UB_of_checkZ23 (a := 14) (b := 13) (U := 72) (dmin := 5) (cmin := 5) (wMax := 6) (symSteps := 4)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) hr (Or.inr hc) rfl

end Zarankiewicz.Z23Certs

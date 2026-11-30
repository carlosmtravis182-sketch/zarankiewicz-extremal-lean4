import ZarankiewiczCore
import ZarankiewiczUpper
import ZarankiewiczZ23Cert

namespace Zarankiewicz.Z23Certs

open Zarankiewicz Zarankiewicz.Z23Cert

set_option maxRecDepth 8192 in
/-- Kernel-verified exact refutation: `Z(13, 13, 2, 3) ≤ 68`
(given `Z(12, 13, 2, 3) ≤ 64` and `Z(13, 12, 2, 3) ≤ 64`, forcing `rdeg ∈ [5..6]` and `cdeg ≥ 5` at 69 edges). -/
theorem z23_13_13_le_68 (hr : Z23UB 12 13 64) (hc : Z23UB 13 12 64) : Z23UB 13 13 68 :=
  z23UB_of_checkZ23 (a := 13) (b := 13) (U := 68) (dmin := 5) (cmin := 5) (wMax := 6) (symSteps := 4)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) hr (Or.inr hc) rfl

end Zarankiewicz.Z23Certs

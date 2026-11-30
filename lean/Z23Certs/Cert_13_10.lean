import ZarankiewiczCore
import ZarankiewiczUpper
import ZarankiewiczZ23Cert

namespace Zarankiewicz.Z23Certs

open Zarankiewicz Zarankiewicz.Z23Cert

set_option maxRecDepth 8192 in
/-- Kernel-verified exact refutation: `Z(13, 10, 2, 3) ≤ 56`
(given `Z(12, 10, 2, 3) ≤ 53`, forcing `rdeg ≥ 4` at 57 edges). -/
theorem z23_13_10_le_56 (hr : Z23UB 12 10 53) : Z23UB 13 10 56 :=
  z23UB_of_checkZ23 (a := 13) (b := 10) (U := 56) (dmin := 4) (cmin := 0) (wMax := 10) (symSteps := 4)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) hr (Or.inl rfl) rfl

end Zarankiewicz.Z23Certs

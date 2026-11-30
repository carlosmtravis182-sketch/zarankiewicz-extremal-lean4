import ZarankiewiczCore
import ZarankiewiczUpper
import ZarankiewiczZ23Cert

namespace Zarankiewicz.Z23Certs

open Zarankiewicz Zarankiewicz.Z23Cert

set_option maxRecDepth 8192 in
/-- Kernel-verified exact refutation: `Z(12, 10, 2, 3) ≤ 53`
(given `Z(11, 10, 2, 3) ≤ 50`, forcing `rdeg ≥ 4` at 54 edges). -/
theorem z23_12_10_le_53 (hr : Z23UB 11 10 50) : Z23UB 12 10 53 :=
  z23UB_of_checkZ23 (a := 12) (b := 10) (U := 53) (dmin := 4) (cmin := 0) (wMax := 10) (symSteps := 4)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) hr (Or.inl rfl) rfl

end Zarankiewicz.Z23Certs

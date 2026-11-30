import ZarankiewiczCore
import ZarankiewiczUpper
import ZarankiewiczZ23Cert

namespace Zarankiewicz.Z23Certs

open Zarankiewicz Zarankiewicz.Z23Cert

set_option maxRecDepth 8192 in
/-- Kernel-verified exact refutation: `Z(9, 12, 2, 3) ≤ 46`
(given `Z(8, 12, 2, 3) ≤ 42`, forcing `rdeg ≥ 5` at 47 edges). -/
theorem z23_9_12_le_46 (hr : Z23UB 8 12 42) : Z23UB 9 12 46 :=
  z23UB_of_checkZ23 (a := 9) (b := 12) (U := 46) (dmin := 5) (cmin := 0) (wMax := 12) (symSteps := 4)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) hr (Or.inl rfl) rfl

end Zarankiewicz.Z23Certs

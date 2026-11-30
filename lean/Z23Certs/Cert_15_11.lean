import ZarankiewiczCore
import ZarankiewiczUpper
import ZarankiewiczZ23Cert

namespace Zarankiewicz.Z23Certs

open Zarankiewicz Zarankiewicz.Z23Cert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- Kernel-verified exact refutation: `Z(15, 11, 2, 3) ≤ 68`
(given `Z(14, 11, 2, 3) ≤ 65`, forcing `rdeg ≥ 4` at 69 edges). -/
theorem z23_15_11_le_68 (hr : Z23UB 14 11 65) : Z23UB 15 11 68 :=
  z23UB_of_checkZ23 (a := 15) (b := 11) (U := 68) (dmin := 4) (cmin := 0) (wMax := 11) (symSteps := 4)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) hr (Or.inl rfl) rfl

end Zarankiewicz.Z23Certs

import ZarankiewiczCore

/-!
# Formal Proof: Z(15, 19, 3, 3) ≥ 136

- Previous best lower bound (Nov 2026 literature): `134` (dfield2026)
- Certified lower bound: `136` (improvement: `+2`)
- Certified upper bound: `139` (prev literature UB: `139`, remaining gap: `3`)
- Witness SHA-256: `e33718ef4797b85f16ceac03e1059368e49beea88400a5d8beccb3421eaccfcf`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `15 × 19` `K_{3,3}`-free witness with `136` ones:
  -- row  0: 1110011010110101110
  -- row  1: 0010101101011100100
  -- row  2: 0101001110011011000
  -- row  3: 1110100110000010101
  -- row  4: 1101110000011100001
  -- row  5: 0110011001101010001
  -- row  6: 1011000100101110010
  -- row  7: 0000111100000111011
  -- row  8: 1000000001011011111
  -- row  9: 0001101010101000111
  -- row 10: 1000110111101001000
  -- row 11: 0101000101100101101
  -- row 12: 0011010111010000011
  -- row 13: 1001101001110010000
  -- row 14: 0011100011000111000
-/
def masks_15_19 : List Nat := [240999, 80596, 55754, 344471, 276539, 284262, 160909, 450800, 514561, 464216, 38833, 370314, 396204, 20057, 58140]

/-- Machine-checked kernel proof that `Z(15, 19, 3, 3) ≥ 136`. -/
theorem zarankiewicz_15_19_ge_136 : ZarankiewiczLowerBound 15 19 136 :=
  zarankiewicz_lower_bound_of_masks masks_15_19 rfl rfl rfl

end Zarankiewicz.Witnesses

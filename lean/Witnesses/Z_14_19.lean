import ZarankiewiczCore

/-!
# Formal Proof: Z(14, 19, 3, 3) ≥ 128

- Previous best lower bound (Nov 2026 literature): `126` (Saurabh2026)
- Certified lower bound: `128` (improvement: `+2`)
- Certified upper bound: `130` (prev literature UB: `130`, remaining gap: `2`)
- Witness SHA-256: `7b2c1105d32b59dbfbd5eb437f286d2b1c43045c0ea0a28b74f8e7cf01394a2c`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `14 × 19` `K_{3,3}`-free witness with `128` ones:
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
-/
def masks_14_19 : List Nat := [240999, 80596, 55754, 344471, 276539, 284262, 160909, 450800, 514561, 464216, 38833, 370314, 396204, 20057]

/-- Machine-checked kernel proof that `Z(14, 19, 3, 3) ≥ 128`. -/
theorem zarankiewicz_14_19_ge_128 : ZarankiewiczLowerBound 14 19 128 :=
  zarankiewicz_lower_bound_of_masks masks_14_19 rfl rfl rfl

end Zarankiewicz.Witnesses

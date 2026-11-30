import ZarankiewiczCore

/-!
# Formal Proof: Z(13, 19, 3, 3) ≥ 120

- Previous best lower bound (Nov 2026 literature): `118` (Saurabh2026)
- Certified lower bound: `120` (improvement: `+2`)
- Certified upper bound: `122` (prev literature UB: `122`, remaining gap: `2`)
- Witness SHA-256: `27039ea9a57b1b878bc5be087ac2f7bb3ef8bbe44bf9730945537fe8ff06c272`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `13 × 19` `K_{3,3}`-free witness with `120` ones:
  -- row  0: 1010001010110011010
  -- row  1: 1100011111001110110
  -- row  2: 0111001110010000101
  -- row  3: 0011111100101000010
  -- row  4: 0110000101111101000
  -- row  5: 0011100011100110100
  -- row  6: 1001101001011001100
  -- row  7: 0101000000101011111
  -- row  8: 0101110010010101010
  -- row  9: 1010110111000001001
  -- row 10: 1000100100110100111
  -- row 11: 0100111001110010001
  -- row 12: 1011010000011110001
-/
def masks_13_19 : List Nat := [183621, 226275, 330190, 136444, 48774, 91932, 105049, 513034, 174394, 295861, 470161, 282226, 292909]

/-- Machine-checked kernel proof that `Z(13, 19, 3, 3) ≥ 120`. -/
theorem zarankiewicz_13_19_ge_120 : ZarankiewiczLowerBound 13 19 120 :=
  zarankiewicz_lower_bound_of_masks masks_13_19 rfl rfl rfl

end Zarankiewicz.Witnesses

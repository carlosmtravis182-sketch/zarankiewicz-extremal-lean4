import ZarankiewiczZ23Exact

/-!
# Pure Lean 4 Kernel-Sound Exact Refutation Engine for `Z(a, b, 2, 3)`

Zero external dependencies (pure Lean 4 `Init` only — no Mathlib, no `native_decide`, no `sorry`).
Formalizes an exact branch-and-bound + contiguous-interval canonicalization refutation checker `checkZ23`
and proves its complete soundness:
  `3 ≤ dmin → Z23UB (a - 1) b (U + 1 - dmin) → checkZ23 a b (U + 1) dmin symSteps = true → Z23UB a b U`.
-/

namespace Zarankiewicz.Z23Cert

/-! ## Section 1: Fast Kernel Bitmask Primitives -/

/-- Brian Kernighan's O(1) check that a natural number has at most `2` set bits (direct kernel primitives). -/
def pop2Ok (x : Nat) : Bool :=
  let y := Nat.land x (Nat.sub x 1)
  Nat.beq (Nat.land y (Nat.sub y 1)) 0

/-- Check `pop2Ok (Nat.land m r)` against every placed row mask `r ∈ rows`. -/
def allCompat (m : Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
    match pop2Ok (Nat.land m r) with
    | true => allCompat m rs
    | false => false

/-- Integer cubic-Jensen lower bound on `∑ d*(d-1)*(d-2)` for `r` rows with sum `≥ s`. -/
def minT6 (r s : Nat) : Nat :=
  match Nat.beq r 0 with
  | true => 0
  | false =>
    let q := Nat.div s r
    Nat.sub (Nat.mul (Nat.mul (Nat.mul 3 q) (Nat.sub q 1)) s)
            (Nat.mul r (Nat.mul (Nat.mul (Nat.mul 2 (Nat.add q 1)) q) (Nat.sub q 1)))

/-- Generate all `(wOrig, m)` masks of width `b` and weight `w` compatible with `rows`
in strictly descending order of `m`, pruning any prefix violating `allCompat`. -/
def genCompatAux (rows : List Nat) (wOrig : Nat) (checkPrev : Bool) (prevM : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0, 0, acc =>
    match checkPrev with
    | true => match Nat.ble prevM acc with | true => [] | false => [(wOrig, acc)]
    | false => [(wOrig, acc)]
  | 0, _ + 1, _ => []
  | b + 1, w, acc =>
    let with1 :=
      match w with
      | 0 => []
      | w' + 1 =>
        let acc1 := Nat.lor acc (Nat.shiftLeft 1 b)
        match allCompat acc1 rows with
        | true => genCompatAux rows wOrig checkPrev prevM b w' acc1
        | false => []
    let with0 :=
      match Nat.ble w b with
      | true => genCompatAux rows wOrig checkPrev prevM b w acc
      | false => []
    with1 ++ with0

def genCompatAcc (rows : List Nat) (wOrig : Nat) (checkPrev : Bool) (prevM : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, 0, acc, tail =>
    match checkPrev with
    | true => match Nat.ble prevM acc with | true => tail | false => (wOrig, acc) :: tail
    | false => (wOrig, acc) :: tail
  | 0, _ + 1, _, tail => tail
  | b + 1, w, acc, tail =>
    let tail0 :=
      match Nat.ble w b with
      | true => genCompatAcc rows wOrig checkPrev prevM b w acc tail
      | false => tail
    match w with
    | 0 => tail0
    | w' + 1 =>
      let acc1 := Nat.lor acc (Nat.shiftLeft 1 b)
      match allCompat acc1 rows with
      | true => genCompatAcc rows wOrig checkPrev prevM b w' acc1 tail0
      | false => tail0

def hasAtLeastLen : Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, _ :: xs => hasAtLeastLen k xs

def takeSum : Nat → List (Nat × Nat) → Nat
  | 0, _ => 0
  | _, [] => 0
  | k + 1, (w, _) :: rest => Nat.add w (takeSum k rest)

def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | true => allList p xs
    | false => false

def filterCompat (m : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (w, cm) :: rest =>
    match pop2Ok (Nat.land cm m) with
    | true => (w, cm) :: filterCompat m rest
    | false => filterCompat m rest

def colCount (c : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (if r.testBit c then 1 else 0) + colCount c rs

def colCountSub (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => (if m.testBit c then 1 else 0) + colCountSub c rest

def colDegsGo (rows : List Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | c, n + 1 => colCount c rows :: colDegsGo rows (c + 1) n

def addMaskDegs (m : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | bit, d :: ds =>
    (match Nat.beq (Nat.land m bit) 0 with | true => d | false => Nat.add d 1) ::
    addMaskDegs m (Nat.add bit bit) ds

def hasAtLeastBits (bit : Nat) : Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | need + 1, (_, m) :: rest =>
    match Nat.beq (Nat.land m bit) 0 with
    | true => hasAtLeastBits bit (need + 1) rest
    | false => hasAtLeastBits bit need rest

def colPrune (cmin rem remE : Nat) (sub : List (Nat × Nat)) : Nat → List Nat → Nat → Bool
  | _, [], deficit => Nat.ble (Nat.add remE 1) deficit
  | bit, d :: ds, deficit =>
    match Nat.ble cmin d with
    | true => colPrune cmin rem remE sub (Nat.add bit bit) ds deficit
    | false =>
      let need := Nat.sub cmin d
      match Nat.ble need rem with
      | false => true
      | true =>
        match hasAtLeastBits bit need sub with
        | false => true
        | true => colPrune cmin rem remE sub (Nat.add bit bit) ds (Nat.add deficit need)

def poolLoop0 (maxT6 rem remE usedT6 : Nat) (recFn : Nat → Nat → List (Nat × Nat) → Bool) :
    List (Nat × Nat) → Bool
  | [] => true
  | (mw, m) :: rest =>
    match Nat.ble remE (Nat.mul mw (Nat.add rem 1)) with
    | false => true
    | true =>
      let nt6 := Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))
      let ok :=
        match Nat.ble (Nat.add nt6 (minT6 rem (Nat.sub remE mw))) maxT6 with
        | false => true
        | true => recFn (Nat.sub remE mw) nt6 (filterCompat m rest)
      match ok with
      | true => poolLoop0 maxT6 rem remE usedT6 recFn rest
      | false => false

def poolRefute0 (maxT6 : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, remE, _, _ => Nat.ble 1 remE
  | rem + 1, remE, usedT6, sub =>
    match Nat.ble (Nat.add usedT6 (minT6 (Nat.add rem 1) remE)) maxT6 with
    | false => true
    | true =>
      match hasAtLeastLen (Nat.add rem 1) sub with
      | false => true
      | true =>
        match Nat.ble remE (takeSum (Nat.add rem 1) sub) with
        | false => true
        | true => poolLoop0 maxT6 rem remE usedT6 (poolRefute0 maxT6 rem) sub

def poolLoopHi (dmin maxT6 needHi usedT6 : Nat) (rows : List Nat)
    (recFn : Nat → List Nat → List (Nat × Nat) → Bool) :
    List (Nat × Nat) → Bool
  | [] => true
  | (_, m) :: rest =>
    match hasAtLeastLen needHi rest with
    | false => true
    | true =>
      let w := Nat.add dmin 1
      let nt6 := Nat.add usedT6 (Nat.mul (Nat.mul w (Nat.sub w 1)) (Nat.sub w 2))
      let ok := recFn nt6 (m :: rows) (filterCompat m rest)
      match ok with
      | true => poolLoopHi dmin maxT6 needHi usedT6 rows recFn rest
      | false => false

def poolRefuteHi (b dmin maxT6 : Nat) : Nat → Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | rem, 0, usedT6, rows, _ =>
    let subLo := genCompatAcc rows dmin false 0 b dmin 0 []
    poolRefute0 maxT6 rem (Nat.mul rem dmin) usedT6 subLo
  | 0, _ + 1, _, _, _ => true
  | rem + 1, needHi + 1, usedT6, rows, subHi =>
    match hasAtLeastLen (Nat.add needHi 1) subHi with
    | false => true
    | true =>
      poolLoopHi dmin maxT6 needHi usedT6 rows (poolRefuteHi b dmin maxT6 rem needHi) subHi

def poolLoop (maxT6 rem remE usedT6 : Nat) (cdeg : List Nat)
    (recFn : Nat → Nat → List Nat → List (Nat × Nat) → Bool) :
    List (Nat × Nat) → Bool
  | [] => true
  | (mw, m) :: rest =>
    match Nat.ble remE (Nat.mul mw (Nat.add rem 1)) with
    | false => true
    | true =>
      let nt6 := Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))
      let ok :=
        match Nat.ble (Nat.add nt6 (minT6 rem (Nat.sub remE mw))) maxT6 with
        | false => true
        | true => recFn (Nat.sub remE mw) nt6 (addMaskDegs m 1 cdeg) (filterCompat m rest)
      match ok with
      | true => poolLoop maxT6 rem remE usedT6 cdeg recFn rest
      | false => false

def poolRefute (cmin maxT6 : Nat) : Nat → Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | 0, remE, _, _, _ => Nat.ble 1 remE
  | rem + 1, remE, usedT6, cdeg, sub =>
    match Nat.ble (Nat.add usedT6 (minT6 (Nat.add rem 1) remE)) maxT6 with
    | false => true
    | true =>
      match hasAtLeastLen (Nat.add rem 1) sub with
      | false => true
      | true =>
        match Nat.ble remE (takeSum (Nat.add rem 1) sub) with
        | false => true
        | true =>
          match colPrune cmin (Nat.add rem 1) remE sub 1 cdeg 0 with
          | true => true
          | false => poolLoop maxT6 rem remE usedT6 cdeg (poolRefute cmin maxT6 rem) sub

/-- Top `k` bits of a contiguous interval `(lo, len)` = bits `[lo + len - k .. lo + len - 1]`. -/
def topBits (lo len k : Nat) : Nat :=
  ((1 <<< k) - 1) <<< (lo + len - k)

/-- Split interval `(lo, len)` into its top `k` bits and bottom `len - k` bits. -/
def splitInterval (lo len k : Nat) : List (Nat × Nat) :=
  (if k > 0 then [(lo + len - k, k)] else []) ++
  (if k < len then [(lo, len - k)] else [])

/-- Canonical generator over contiguous intervals `classes : List (Nat × Nat)`,
emitting `(m, refinedClasses)` pairs. -/
def genCanonK (rows : List Nat) (lo len cur : Nat)
    (cont : Nat → Nat → List (Nat × Nat) → List (Nat × List (Nat × Nat)))
    (k : Nat) : Nat → List (Nat × List (Nat × Nat))
  | 0 => []
  | f + 1 =>
    let nm := cur ||| topBits lo len k
    if allCompat nm rows then
      cont k nm (splitInterval lo len k) ++ genCanonK rows lo len cur cont (k + 1) f
    else []

def genCanon (rows : List Nat) (prevW prevM : Nat) (hasPrev : Bool) (w : Nat) :
    List (Nat × Nat) → Nat → Nat → List (Nat × List (Nat × Nat))
  | [], 0, cur =>
    if hasPrev && w == prevW && cur >= prevM then []
    else [(cur, [])]
  | [], _ + 1, _ => []
  | (lo, len) :: rest, remW, cur =>
    let maxK := if len < remW then len else remW
    genCanonK rows lo len cur
      (fun k nm sp =>
        (genCanon rows prevW prevM hasPrev w rest (remW - k) nm).map
          (fun (m, rcls) => (m, sp ++ rcls)))
      0 (maxK + 1)

def buildPoolGo (b dmin prevW prevM : Nat) (hasPrev : Bool) (rows : List Nat) (w : Nat) :
    Nat → List (Nat × Nat)
  | 0 => []
  | f + 1 =>
    genCompatAux rows w (hasPrev && w == prevW) prevM b w 0 ++
    (if w > dmin then buildPoolGo b dmin prevW prevM hasPrev rows (w - 1) f else [])

def buildPool (b dmin wHi prevW prevM : Nat) (hasPrev : Bool) (rows : List Nat) : List (Nat × Nat) :=
  if wHi >= dmin then buildPoolGo b dmin prevW prevM hasPrev rows wHi (wHi - dmin + 1) else []

def buildPoolGoFast (b dmin prevW prevM : Nat) (hasPrev : Bool) (rows : List Nat) (w : Nat) :
    Nat → List (Nat × Nat)
  | 0 => []
  | f + 1 =>
    let tail := match Nat.ble (Nat.add dmin 1) w with
                | true => buildPoolGoFast b dmin prevW prevM hasPrev rows (Nat.sub w 1) f
                | false => []
    genCompatAcc rows w (match hasPrev with | true => Nat.beq w prevW | false => false) prevM b w 0 tail

def buildPoolFast (b dmin wHi prevW prevM : Nat) (hasPrev : Bool) (rows : List Nat) : List (Nat × Nat) :=
  match Nat.ble dmin wHi with
  | true => buildPoolGoFast b dmin prevW prevM hasPrev rows wHi (Nat.add (Nat.sub wHi dmin) 1)
  | false => []

def allDesc (wLo : Nat) (f : Nat → Bool) (w : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 => f w && (if w > wLo then allDesc wLo f (w - 1) fuel else true)

def symRefute (b dmin cmin maxT6 : Nat) :
    Nat → Nat → Nat → Nat → Bool → Nat → List Nat → List (Nat × Nat) → Nat → Bool
  | 0, remE, _, _, _, _, _, _, _ => remE > 0
  | rem + 1, remE, prevW, prevM, hasPrev, usedT6, rows, classes, symFuel =>
    if remE < (rem + 1) * dmin || remE > (rem + 1) * prevW then true
    else if usedT6 + minT6 (rem + 1) remE > maxT6 then true
    else
      let wHi0 := remE - rem * dmin
      let wHi := if prevW < wHi0 then prevW else wHi0
      if classes.length == b || symFuel == 0 then
        if cmin == 0 then
          if wHi == dmin + 1 then
            let subHi := genCompatAcc rows wHi (hasPrev && wHi == prevW) prevM b wHi 0 []
            poolRefuteHi b dmin maxT6 (rem + 1) (remE - (rem + 1) * dmin) usedT6 rows subHi
          else
            let sub := buildPoolFast b dmin wHi prevW prevM hasPrev rows
            poolRefute0 maxT6 (rem + 1) remE usedT6 sub
        else
          let sub := buildPoolFast b dmin wHi prevW prevM hasPrev rows
          poolRefute cmin maxT6 (rem + 1) remE usedT6 (colDegsGo rows 0 b) sub
      else
        let wLo0 := (remE + rem) / (rem + 1)
        let wLo := if dmin > wLo0 then dmin else wLo0
        if wHi >= wLo then
          allDesc wLo (fun w =>
            let nt6 := usedT6 + w * (w - 1) * (w - 2)
            if nt6 + minT6 rem (remE - w) > maxT6 then true
            else
              let cands := genCanon rows prevW prevM hasPrev w classes w 0
              allList (fun (m, ncls) =>
                symRefute b dmin cmin maxT6 rem (remE - w) w m true nt6 (m :: rows) ncls (symFuel - 1)) cands
          ) wHi (wHi - wLo + 1)
        else true

def checkZ23 (a b E dmin cmin wMax symSteps : Nat) : Bool :=
  if b == 0 then E > 0
  else symRefute b dmin cmin (b * (b - 1) * (b - 2)) a E wMax 0 false 0 [] [(0, b)] symSteps

/-! ## Section 2: Bitwise & `pop2Ok` Soundness (Arbitrary Width `b : Nat`) -/

theorem testBit_zero_eq (x : Nat) : x.testBit 0 = decide (x % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm 1 x, Nat.and_one_is_mod]
  by_cases h : x % 2 = 1
  · simp [h]
  · have : x % 2 = 0 := by omega
    simp [this]

theorem testBit_succ_div2 (x k : Nat) : x.testBit (k + 1) = (x / 2).testBit k := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem countBitsBelow_succ_shift (x b : Nat) :
    countBitsBelow x (b + 1) = countBitsBelow (x / 2) b + (if x % 2 = 1 then 1 else 0) := by
  induction b with
  | zero =>
    unfold countBitsBelow
    rw [testBit_zero_eq]
    by_cases h : x % 2 = 1 <;> simp [h, countBitsBelow]
  | succ k ih =>
    change countBitsBelow x (k + 1) + (if x.testBit (k + 1) then 1 else 0) =
           countBitsBelow (x / 2) k + (if (x / 2).testBit k then 1 else 0) + (if x % 2 = 1 then 1 else 0)
    rw [ih, testBit_succ_div2]
    omega

theorem land_div2 (x y : Nat) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [← testBit_succ_div2, Nat.testBit_and, Nat.testBit_and, testBit_succ_div2, testBit_succ_div2]

theorem land_mod2 (x y : Nat) : (x &&& y) % 2 = if (x % 2 = 1 ∧ y % 2 = 1) then 1 else 0 := by
  have h0 : (x &&& y).testBit 0 = (x.testBit 0 && y.testBit 0) := Nat.testBit_and x y 0
  rw [testBit_zero_eq, testBit_zero_eq, testBit_zero_eq] at h0
  by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1
  · simp only [hx, hy, decide_true, Bool.and_true, decide_eq_true_eq] at h0
    simp [hx, hy, h0]
  · simp only [hx, hy, decide_true, decide_false, Bool.and_false, decide_eq_false_iff_not] at h0
    simp only [hx, hy, and_false, ite_false]; omega
  · simp only [hx, hy, decide_false, Bool.false_and, decide_eq_false_iff_not] at h0
    simp only [hx, hy, false_and, ite_false]; omega
  · simp only [hx, hy, decide_false, Bool.false_and, decide_eq_false_iff_not] at h0
    simp only [hx, hy, false_and, ite_false]; omega

theorem countBitsBelow_zero (n : Nat) : countBitsBelow 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold countBitsBelow; rw [Nat.zero_testBit, ih]; rfl

theorem countBitsBelow_and_pred {x b : Nat} (hpos : 0 < x) (hlt : x < 2 ^ b) :
    countBitsBelow (x &&& (x - 1)) b + 1 = countBitsBelow x b := by
  induction b generalizing x with
  | zero => simp at hlt; omega
  | succ k ih =>
    rw [countBitsBelow_succ_shift (x &&& (x - 1)) k, countBitsBelow_succ_shift x k]
    rw [land_div2, land_mod2]
    by_cases hodd : x % 2 = 1
    · have hprev_div : (x - 1) / 2 = x / 2 := by omega
      have hprev_mod : (x - 1) % 2 = 0 := by omega
      rw [hprev_div, Nat.and_self]
      simp [hodd, hprev_mod]
    · have heven : x % 2 = 0 := by omega
      have hprev_div : (x - 1) / 2 = x / 2 - 1 := by omega
      have hpos2 : 0 < x / 2 := by omega
      have hlt2 : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
      rw [hprev_div]
      simp [heven]
      exact ih hpos2 hlt2

theorem countBitsBelow_eq_zero_iff {x b : Nat} (hlt : x < 2 ^ b) :
    countBitsBelow x b = 0 ↔ x = 0 := by
  constructor
  · intro hz
    by_cases hpos : 0 < x
    · have := countBitsBelow_and_pred hpos hlt; omega
    · omega
  · intro hx; subst hx; exact countBitsBelow_zero b

theorem countBitsBelow_eq_of_lt {x b1 b2 : Nat} (hlt : x < 2 ^ b1) (hle : b1 ≤ b2) :
    countBitsBelow x b2 = countBitsBelow x b1 := by
  induction hle with
  | refl => rfl
  | step hle' ih =>
    rename_i k
    change countBitsBelow x k + (if x.testBit k then 1 else 0) = countBitsBelow x b1
    have hxlt : x < 2 ^ k := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle')
    have hbit : x.testBit k = false := Nat.testBit_lt_two_pow hxlt
    rw [hbit]; simp [ih]

theorem countBitsBelow_congr {x y b : Nat} (h : ∀ c < b, x.testBit c = y.testBit c) :
    countBitsBelow x b = countBitsBelow y b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    unfold countBitsBelow
    rw [ih (fun c hc => h c (by omega)), h k (by omega)]

theorem eq_of_testBit_lt {x y b : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (h : ∀ c < b, x.testBit c = y.testBit c) : x = y := by
  apply Nat.eq_of_testBit_eq; intro c
  by_cases hc : c < b
  · exact h c hc
  · have h1 : x.testBit c = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : y.testBit c = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

theorem land_lt_two_pow {x y b : Nat} (hx : x < 2 ^ b) : (x &&& y) < 2 ^ b :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx

theorem lor_lt_two_pow {x y b : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b) : (x ||| y) < 2 ^ b :=
  Nat.or_lt_two_pow hx hy

theorem pop2Ok_iff_countBitsBelow {x b : Nat} (hx : x < 2 ^ b) :
    pop2Ok x = true ↔ countBitsBelow x b ≤ 2 := by
  unfold pop2Ok
  rw [Nat.beq_eq]
  let y := x &&& (x - 1)
  change (y &&& (y - 1) = 0) ↔ countBitsBelow x b ≤ 2
  have hy_lt : y < 2 ^ b := land_lt_two_pow hx
  have hz_lt : (y &&& (y - 1)) < 2 ^ b := land_lt_two_pow hy_lt
  by_cases hx0 : x = 0
  · subst hx0; simp [y, countBitsBelow_zero]
  · have h1 : countBitsBelow y b + 1 = countBitsBelow x b :=
      countBitsBelow_and_pred (by omega : 0 < x) hx
    by_cases hy0 : y = 0
    · simp only [hy0, Nat.zero_sub, Nat.and_zero, true_iff]
      have : countBitsBelow y b = 0 := by rw [hy0]; exact countBitsBelow_zero b
      omega
    · have h2 := countBitsBelow_and_pred (by omega : 0 < y) hy_lt
      rw [← countBitsBelow_eq_zero_iff hz_lt]
      omega

theorem pop2Ok_of_countBitsBelow {x b : Nat} (hx : x < 2 ^ b)
    (hcnt : countBitsBelow x b ≤ 2) : pop2Ok x = true :=
  (pop2Ok_iff_countBitsBelow hx).mpr hcnt

theorem countBitsBelow_of_pop2Ok {x b : Nat} (hx : x < 2 ^ b)
    (hok : pop2Ok x = true) : countBitsBelow x b ≤ 2 :=
  (pop2Ok_iff_countBitsBelow hx).mp hok

theorem pop2Ok_mono_sub {x y b : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (hsub : ∀ c < b, x.testBit c = true → y.testBit c = true) (hyok : pop2Ok y = true) :
    pop2Ok x = true := by
  have hyle := countBitsBelow_of_pop2Ok hy hyok
  have hle : countBitsBelow x b ≤ countBitsBelow y b := by
    clear hyok hyle hx hy
    induction b with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      unfold countBitsBelow
      have ih' := ih (fun c hc => hsub c (by omega))
      cases hxc : x.testBit k
      · simp; omega
      · rw [hsub k (by omega) hxc]; simp; omega
  exact pop2Ok_of_countBitsBelow hx (by omega)

theorem allCompat_of_forall {m : Nat} {rows : List Nat}
    (h : ∀ r ∈ rows, pop2Ok (m &&& r) = true) : allCompat m rows = true := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold allCompat
    have h1 : pop2Ok (Nat.land m r) = true := h r (List.Mem.head _)
    rw [h1]
    exact ih (fun r' hr' => h r' (List.Mem.tail _ hr'))

theorem allCompat_mem {m r : Nat} {rows : List Nat}
    (h : allCompat m rows = true) (hr : r ∈ rows) : pop2Ok (m &&& r) = true := by
  induction rows with
  | nil => cases hr
  | cons a as ih =>
    unfold allCompat at h
    cases ha : pop2Ok (Nat.land m a)
    · rw [ha] at h; contradiction
    · rw [ha] at h
      cases hr with | head => exact ha | tail _ hm => exact ih h hm

theorem allCompat_mono_sub {m1 m2 b : Nat} {rows : List Nat}
    (hm1 : m1 < 2 ^ b) (hm2 : m2 < 2 ^ b)
    (hsub : ∀ c < b, m1.testBit c = true → m2.testBit c = true)
    (h2 : allCompat m2 rows = true) : allCompat m1 rows = true := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold allCompat at h2 ⊢
    cases hr : pop2Ok (Nat.land m2 r)
    · rw [hr] at h2; contradiction
    · rw [hr] at h2
      have h1 : pop2Ok (Nat.land m1 r) = true := by
        apply pop2Ok_mono_sub (land_lt_two_pow hm1) (land_lt_two_pow hm2) _ hr
        intro c hc hb1
        rw [Nat.testBit_and, Bool.and_eq_true] at hb1 ⊢
        exact ⟨hsub c hc hb1.1, hb1.2⟩
      rw [h1]; exact ih h2

theorem allList_sound {α : Type} {p : α → Bool} {L : List α}
    (h : allList p L = true) {x : α} (hx : x ∈ L) : p x = true := by
  induction L with
  | nil => cases hx
  | cons a rest ih =>
    unfold allList at h
    cases ha : p a
    · rw [ha] at h; contradiction
    · rw [ha] at h
      cases hx with
      | head => exact ha
      | tail _ hmem => exact ih h hmem

theorem allDesc_sound {wLo : Nat} {f : Nat → Bool} {w fuel : Nat}
    (h : allDesc wLo f w fuel = true) {x : Nat}
    (hge : wLo ≤ x) (hle : x ≤ w) (hfuel : w - wLo + 1 ≤ fuel) : f x = true := by
  induction fuel generalizing w with
  | zero => omega
  | succ k ih =>
    unfold allDesc at h; rw [Bool.and_eq_true] at h
    by_cases heq : x = w
    · subst heq; exact h.1
    · have hgt : w > wLo := by omega
      have h2 := h.2
      simp only [hgt, ite_true] at h2
      exact ih h2 (by omega) (by omega)

/-! ## Section 3: List Weight Sums & Cubic-Jensen Bound -/

def sumPop (b : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => countBitsBelow m b + sumPop b ms

def sumT6 (b : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms =>
    let d := countBitsBelow m b
    d * (d - 1) * (d - 2) + sumT6 b ms

theorem sumPop_append (b : Nat) (L1 L2 : List Nat) :
    sumPop b (L1 ++ L2) = sumPop b L1 + sumPop b L2 := by
  induction L1 with
  | nil => simp [sumPop]
  | cons m ms ih => simp [sumPop, ih, Nat.add_assoc]

theorem sumT6_append (b : Nat) (L1 L2 : List Nat) :
    sumT6 b (L1 ++ L2) = sumT6 b L1 + sumT6 b L2 := by
  induction L1 with
  | nil => simp [sumT6]
  | cons m ms ih => simp [sumT6, ih, Nat.add_assoc]

theorem sumPop_ge_mul {b dmin : Nat} {L : List Nat}
    (h : ∀ m ∈ L, dmin ≤ countBitsBelow m b) : L.length * dmin ≤ sumPop b L := by
  induction L with
  | nil => simp [sumPop]
  | cons m ms ih =>
    simp only [List.length_cons, sumPop, Nat.succ_mul]
    have h1 := h m (List.Mem.head _)
    have h2 := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem sumPop_le_mul {b wmax : Nat} {L : List Nat}
    (h : ∀ m ∈ L, countBitsBelow m b ≤ wmax) : sumPop b L ≤ L.length * wmax := by
  induction L with
  | nil => simp [sumPop]
  | cons m ms ih =>
    simp only [List.length_cons, sumPop, Nat.succ_mul]
    have h1 := h m (List.Mem.head _)
    have h2 := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem list_cubic_jensen (b q : Nat) (L : List Nat) :
    3 * q * (q - 1) * sumPop b L ≤ sumT6 b L + L.length * (2 * (q + 1) * q * (q - 1)) := by
  induction L with
  | nil => simp [sumPop, sumT6]
  | cons m ms ih =>
    simp only [sumPop, sumT6, List.length_cons]
    have hp := cubic_jensen_point q (countBitsBelow m b)
    have hmul : 3 * q * (q - 1) * (countBitsBelow m b + sumPop b ms) =
                3 * q * (q - 1) * countBitsBelow m b + 3 * q * (q - 1) * sumPop b ms :=
      Nat.mul_add _ _ _
    have hlen : (ms.length + 1) * (2 * (q + 1) * q * (q - 1)) =
                ms.length * (2 * (q + 1) * q * (q - 1)) + 2 * (q + 1) * q * (q - 1) :=
      Nat.succ_mul _ _
    omega

theorem nat_ble_false_iff {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]
    by_cases hle : a ≤ b
    · have := Nat.ble_eq.mpr hle; rw [h] at this; contradiction
    · omega
  · have := Nat.ble_eq.mp h; simp; omega

theorem minT6_le_sumT6 {b remE : Nat} {L : List Nat} (hge : remE ≤ sumPop b L) :
    minT6 L.length remE ≤ sumT6 b L := by
  unfold minT6
  cases hlen : L.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hne : Nat.beq (k + 1) 0 = false := by
      cases hb : Nat.beq (k + 1) 0
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    rw [hne]
    let q := remE / (k + 1)
    have hj := list_cubic_jensen b q L
    rw [hlen] at hj
    have hmono : 3 * q * (q - 1) * remE ≤ 3 * q * (q - 1) * sumPop b L :=
      Nat.mul_le_mul_left _ hge
    change 3 * q * (q - 1) * remE - (k + 1) * (2 * (q + 1) * q * (q - 1)) ≤ sumT6 b L
    dsimp only [q] at hj hmono ⊢
    omega

/-! ## Section 4: `poolRefute` & `buildPool` Soundness -/

def SortedDescW : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | (w1, _) :: (w2, m2) :: rest => w2 ≤ w1 ∧ SortedDescW ((w2, m2) :: rest)

theorem sortedDescW_tail {x : Nat × Nat} {xs : List (Nat × Nat)}
    (h : SortedDescW (x :: xs)) : SortedDescW xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

theorem sortedDescW_ge_mem {w m : Nat} {rest : List (Nat × Nat)}
    (hs : SortedDescW ((w, m) :: rest)) {w' m' : Nat} (hmem : (w', m') ∈ rest) : w' ≤ w := by
  induction rest generalizing w m with
  | nil => cases hmem
  | cons p ps ih =>
    obtain ⟨w2, m2⟩ := p
    cases hmem with
    | head => exact hs.1
    | tail _ hmem' => exact Nat.le_trans (ih hs.2 hmem') hs.1

theorem sortedDescW_append {L1 L2 : List (Nat × Nat)}
    (h1 : SortedDescW L1) (h2 : SortedDescW L2)
    (hcross : ∀ p ∈ L1, ∀ q ∈ L2, q.1 ≤ p.1) : SortedDescW (L1 ++ L2) := by
  induction L1 with
  | nil => simpa using h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L2 with
      | nil => trivial
      | cons b bs =>
        exact ⟨hcross a (List.Mem.head _) b (List.Mem.head _), h2⟩
    | cons a2 rest' =>
      refine ⟨h1.1, ih h1.2 (fun p hp q hq => hcross p (List.Mem.tail _ hp) q hq)⟩

theorem mem_filterCompat {m w cm : Nat} {L : List (Nat × Nat)} :
    (w, cm) ∈ filterCompat m L ↔ (w, cm) ∈ L ∧ pop2Ok (cm &&& m) = true := by
  induction L with
  | nil => simp [filterCompat]
  | cons p ps ih =>
    obtain ⟨w1, m1⟩ := p
    unfold filterCompat
    cases hok : pop2Ok (Nat.land m1 m)
    · simp only [List.mem_cons, ih]
      constructor
      · intro ⟨hmem, hp⟩; exact ⟨Or.inr hmem, hp⟩
      · intro ⟨hmem, hp⟩
        rcases hmem with heq | hmem
        · cases heq; change pop2Ok (Nat.land cm m) = true at hp; rw [hok] at hp; contradiction
        · exact ⟨hmem, hp⟩
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with heq | ⟨hmem, hp⟩
        · cases heq; exact ⟨Or.inl rfl, hok⟩
        · exact ⟨Or.inr hmem, hp⟩
      · intro ⟨hmem, hp⟩
        rcases hmem with heq | hmem
        · exact Or.inl heq
        · exact Or.inr ⟨hmem, hp⟩

theorem sortedDescW_filterCompat {m : Nat} {L : List (Nat × Nat)}
    (hs : SortedDescW L) : SortedDescW (filterCompat m L) := by
  induction L with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨w1, m1⟩ := p
    unfold filterCompat
    cases hok : pop2Ok (Nat.land m1 m)
    · exact ih (sortedDescW_tail hs)
    · have iht := ih (sortedDescW_tail hs)
      cases hflt : filterCompat m ps with
      | nil => trivial
      | cons q qs =>
        obtain ⟨w2, m2⟩ := q
        rw [hflt] at iht
        refine ⟨?_, iht⟩
        have hmem_ps := (mem_filterCompat.mp (by rw [hflt]; exact List.Mem.head _)).1
        exact sortedDescW_ge_mem hs hmem_ps

theorem takeSum_le_cons {w0 m0 : Nat} {rest : List (Nat × Nat)}
    (hs : SortedDescW ((w0, m0) :: rest)) (k : Nat) :
    takeSum k rest ≤ takeSum k ((w0, m0) :: rest) := by
  induction k generalizing w0 m0 rest with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    cases rest with
    | nil => simp [takeSum]
    | cons p ps =>
      obtain ⟨w1, m1⟩ := p
      simp only [takeSum]
      have hle : w1 ≤ w0 := hs.1
      have iht := ih hs.2
      change w1 + takeSum k ps ≤ w0 + takeSum k ((w1, m1) :: ps)
      omega

theorem remove_nodup {α : Type} {x : α} {L : List α} (hnd : L.Nodup) (hmem : x ∈ L) :
    ∃ L1 L2, L = L1 ++ x :: L2 ∧ x ∉ L1 ∧ x ∉ L2 := by
  induction L with
  | nil => cases hmem
  | cons a rest ih =>
    have ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    cases hmem with
    | head => exact ⟨[], rest, rfl, by simp, ha_not⟩
    | tail _ hm =>
      obtain ⟨L1, L2, heq, h1, h2⟩ := ih hrest_nd hm
      have hne : x ≠ a := fun h => ha_not (h ▸ hm)
      exact ⟨a :: L1, L2, by rw [heq]; rfl, by simp [hne, h1], h2⟩

theorem nodup_sub_le_takeSum {b : Nat} {R : List Nat} {sub : List (Nat × Nat)}
    (hnd : R.Nodup) (hs : SortedDescW sub)
    (hsub : ∀ m ∈ R, (countBitsBelow m b, m) ∈ sub) :
    R.length ≤ sub.length ∧ sumPop b R ≤ takeSum R.length sub := by
  induction sub generalizing R with
  | nil =>
    cases R with
    | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    | cons m _ => cases hsub m (List.Mem.head _)
  | cons p rest ih =>
    obtain ⟨w0, m0⟩ := p
    have hst := sortedDescW_tail hs
    by_cases hm0 : m0 ∈ R
    · obtain ⟨R1, R2, heq, hnot1, hnot2⟩ := remove_nodup hnd hm0
      let R' := R1 ++ R2
      have hnd' : R'.Nodup := by
        rw [heq] at hnd
        have h1 := List.nodup_append.mp hnd
        exact List.nodup_append.mpr ⟨h1.1, (List.nodup_cons.mp h1.2.1).2,
          fun a ha c hc => h1.2.2 a ha c (List.Mem.tail _ hc)⟩
      have hsub' : ∀ m ∈ R', (countBitsBelow m b, m) ∈ rest := by
        intro m hm
        have hmR : m ∈ R := by
          rw [heq]; simp only [R', List.mem_append] at hm
          rcases hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.Mem.tail _ h2)
        have hne : m ≠ m0 := by
          intro h; subst h; simp only [R', List.mem_append] at hm
          rcases hm with h1 | h2
          · exact hnot1 h1
          · exact hnot2 h2
        have hmem := hsub m hmR
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ ht => exact ht
      have ⟨hlen', hsum'⟩ := ih hnd' hst hsub'
      have hw0 : countBitsBelow m0 b ≤ w0 := by
        have hm := hsub m0 hm0
        cases hm with
        | head => exact Nat.le_refl _
        | tail _ ht => exact sortedDescW_ge_mem hs ht
      have hlen_eq : R.length = R'.length + 1 := by
        rw [heq]; simp [R', List.length_append]; omega
      have hsum_eq : sumPop b R = sumPop b R' + countBitsBelow m0 b := by
        rw [heq, sumPop_append, sumPop_append]; simp [sumPop]; omega
      refine ⟨by simp [hlen_eq]; omega, ?_⟩
      rw [hlen_eq, hsum_eq]; simp only [takeSum]
      change sumPop b R' + countBitsBelow m0 b ≤ w0 + takeSum R'.length rest; omega
    · have hsub' : ∀ m ∈ R, (countBitsBelow m b, m) ∈ rest := by
        intro m hm
        have hmem := hsub m hm
        cases hmem with
        | head => exact absurd hm hm0
        | tail _ ht => exact ht
      have ⟨hlen', hsum'⟩ := ih hnd hst hsub'
      have hts := takeSum_le_cons hs R.length
      exact ⟨by simp; omega, Nat.le_trans hsum' hts⟩

/-- Pairwise distinctness of `K_{2,3}`-free rows of weight `≥ 3`. -/
theorem nodup_of_pairwise_compat {b : Nat} {R : List Nat}
    (hlt : ∀ m ∈ R, m < 2 ^ b) (hge3 : ∀ m ∈ R, 3 ≤ countBitsBelow m b)
    (hpw : R.Pairwise (fun x y => pop2Ok (x &&& y) = true)) : R.Nodup := by
  induction R with
  | nil => exact List.nodup_nil
  | cons m ms ih =>
    have ⟨hm_pw, hms_pw⟩ := List.pairwise_cons.mp hpw
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx => hlt x (List.Mem.tail _ hx)) (fun x hx => hge3 x (List.Mem.tail _ hx)) hms_pw⟩
    intro hmem
    have hok := hm_pw m hmem
    have hand : (m &&& m) = m := Nat.and_self m
    rw [hand] at hok
    have hle2 := countBitsBelow_of_pop2Ok (hlt m (List.Mem.head _)) hok
    have h3 := hge3 m (List.Mem.head _)
    omega

theorem pairwise_remove {α : Type} {P : α → α → Prop} (hsym : ∀ x y, P x y → P y x)
    {L1 L2 : List α} {x : α} (hpw : (L1 ++ x :: L2).Pairwise P) :
    (L1 ++ L2).Pairwise P ∧ (∀ y ∈ L1 ++ L2, P y x) := by
  have h1 := List.pairwise_append.mp hpw
  have ⟨hx_L2, hL2_pw⟩ := List.pairwise_cons.mp h1.2.1
  refine ⟨List.pairwise_append.mpr ⟨h1.1, hL2_pw, fun a ha b hb => h1.2.2 a ha b (List.Mem.tail _ hb)⟩, ?_⟩
  intro y hy
  simp only [List.mem_append] at hy
  rcases hy with hy1 | hy2
  · exact h1.2.2 y hy1 x (List.Mem.head _)
  · exact hsym x y (hx_L2 y hy2)

theorem colCount_append (c : Nat) (L1 L2 : List Nat) :
    colCount c (L1 ++ L2) = colCount c L1 + colCount c L2 := by
  induction L1 with
  | nil => simp [colCount]
  | cons x xs ih => simp only [List.cons_append, colCount, ih]; omega

theorem colCount_le_length (c : Nat) (R : List Nat) : colCount c R ≤ R.length := by
  induction R with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => unfold colCount; cases x.testBit c <;> simp <;> omega

theorem land_two_pow_ne_zero (m c : Nat) : ((m &&& (2 ^ c)) != 0) = m.testBit c := by
  cases hb : m.testBit c
  · apply Bool.eq_false_iff.mpr
    simp only [bne_iff_ne, ne_eq, Decidable.not_not]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hck : c = k
    · subst hck; simp [hb]
    · simp [hck]
  · simp only [bne_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun x => x.testBit c) h0
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, hb] at this
    simp at this

theorem hasAtLeastBits_true_of_le (c : Nat) : ∀ (need : Nat) (sub : List (Nat × Nat)),
    need ≤ colCountSub c sub → hasAtLeastBits (2 ^ c) need sub = true := by
  intro need sub
  induction sub generalizing need with
  | nil =>
    cases need with
    | zero => intro _; rfl
    | succ _ => intro h; simp [colCountSub] at h
  | cons p rest ih =>
    obtain ⟨_, m⟩ := p
    cases need with
    | zero => intro _; rfl
    | succ n =>
      intro h; unfold hasAtLeastBits; unfold colCountSub at h
      have htb := land_two_pow_ne_zero m c
      cases hbit : m.testBit c
      · have h0 : Nat.beq (Nat.land m (2 ^ c)) 0 = true := by
          rw [hbit] at htb
          cases hq : Nat.beq (Nat.land m (2 ^ c)) 0
          · have hne : (m &&& 2 ^ c) ≠ 0 := by intro he; change Nat.land m (2 ^ c) = 0 at he; rw [he] at hq; simp at hq
            have : ((m &&& 2 ^ c) != 0) = true := bne_iff_ne.mpr hne
            rw [this] at htb; contradiction
          · rfl
        rw [h0]
        simp only [hbit, Bool.false_eq_true, ite_false] at h
        exact ih (n + 1) (by omega)
      · have h1 : Nat.beq (Nat.land m (2 ^ c)) 0 = false := by
          rw [hbit] at htb
          cases hq : Nat.beq (Nat.land m (2 ^ c)) 0
          · rfl
          · have he : (m &&& 2 ^ c) = 0 := Nat.beq_eq.mp hq
            rw [he] at htb; simp at htb
        rw [h1]
        simp only [hbit, ite_true] at h
        exact ih n (by omega)

theorem colCount_le_colCountSub {b : Nat} (c : Nat) :
    ∀ (sub : List (Nat × Nat)) (R : List Nat),
      R.Nodup → (∀ m ∈ R, (countBitsBelow m b, m) ∈ sub) → colCount c R ≤ colCountSub c sub := by
  intro sub
  induction sub with
  | nil =>
    intro R _ hsub
    cases R with
    | nil => exact Nat.le_refl 0
    | cons m _ => cases hsub m (List.Mem.head _)
  | cons p rest ih =>
    obtain ⟨w, m0⟩ := p
    intro R hnd hsub
    unfold colCountSub
    by_cases hm0 : m0 ∈ R
    · obtain ⟨R1, R2, heq, hnot1, hnot2⟩ := remove_nodup hnd hm0
      let R' := R1 ++ R2
      have hnd' : R'.Nodup := by
        rw [heq] at hnd
        have h1 := List.nodup_append.mp hnd
        have h2 := List.nodup_cons.mp h1.2.1
        exact List.nodup_append.mpr ⟨h1.1, h2.2, fun a ha b hb => h1.2.2 a ha b (List.Mem.tail _ hb)⟩
      have hsub' : ∀ m ∈ R', (countBitsBelow m b, m) ∈ rest := by
        intro m hm
        have hmR : m ∈ R := by
          rw [heq]; simp only [R', List.mem_append] at hm
          rcases hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.Mem.tail _ h2)
        have hne : m ≠ m0 := by
          intro h; subst h; simp only [R', List.mem_append] at hm
          rcases hm with h1 | h2
          · exact hnot1 h1
          · exact hnot2 h2
        cases hsub m hmR with
        | head => exact absurd rfl hne
        | tail _ ht => exact ht
      have hle := ih R' hnd' hsub'
      have hcnt : colCount c R = (if m0.testBit c then 1 else 0) + colCount c R' := by
        rw [heq, colCount_append, colCount_append]; simp only [colCount]; omega
      omega
    · have hsub' : ∀ m ∈ R, (countBitsBelow m b, m) ∈ rest := by
        intro m hm
        cases hsub m hm with
        | head => exact absurd hm hm0
        | tail _ ht => exact ht
      have hle := ih R hnd hsub'
      omega

def sumColCount (R : List Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | c, n + 1 => colCount c R + sumColCount R (c + 1) n

theorem sumColCount_nil (c n : Nat) : sumColCount [] c n = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih => simp only [sumColCount, colCount, ih]

theorem sumColCount_cons (m : Nat) (R : List Nat) (c n : Nat) :
    sumColCount (m :: R) c n = sumColCount [m] c n + sumColCount R c n := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [sumColCount, colCount, ih (c + 1)]; omega

theorem sumColCount_single_succ (m c n : Nat) :
    sumColCount [m] c (n + 1) = sumColCount [m] c n + (if m.testBit (c + n) then 1 else 0) := by
  induction n generalizing c with
  | zero => simp [sumColCount, colCount]
  | succ k ih =>
    change colCount c [m] + sumColCount [m] (c + 1) (k + 1) =
           colCount c [m] + sumColCount [m] (c + 1) k + (if m.testBit (c + (k + 1)) then 1 else 0)
    rw [ih (c + 1)]
    have hidx : c + 1 + k = c + (k + 1) := by omega
    rw [hidx]; omega

theorem sumColCount_single (m b : Nat) : sumColCount [m] 0 b = countBitsBelow m b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [sumColCount_single_succ, ih]; simp [countBitsBelow]

theorem sumColCount_eq_sumPop (b : Nat) (R : List Nat) : sumColCount R 0 b = sumPop b R := by
  induction R with
  | nil => exact sumColCount_nil 0 b
  | cons m ms ih =>
    rw [sumColCount_cons, sumColCount_single, ih]; rfl

theorem colPrune_false {b cmin rem remE : Nat} {sub : List (Nat × Nat)} {R : List Nat}
    (hnd : R.Nodup) (hlen : R.length = rem) (hsub : ∀ m ∈ R, (countBitsBelow m b, m) ∈ sub) :
    ∀ (c0 : Nat) (cdeg : List Nat) (def0 : Nat),
      (∀ i < cdeg.length, cmin ≤ cdeg.getD i 0 + colCount (c0 + i) R) →
      def0 + sumColCount R c0 cdeg.length ≤ remE →
      colPrune cmin rem remE sub (2 ^ c0) cdeg def0 = false := by
  intro c0 cdeg
  induction cdeg generalizing c0 with
  | nil =>
    intro def0 _ hle
    unfold colPrune; simp [sumColCount] at hle
    exact nat_ble_false_iff.mpr (by change def0 < remE + 1; omega)
  | cons d ds ih =>
    intro def0 hcmin hle
    unfold colPrune
    have hpow2 : Nat.add (2 ^ c0) (2 ^ c0) = 2 ^ (c0 + 1) := by change 2 ^ c0 + 2 ^ c0 = _; rw [Nat.pow_succ]; omega
    rw [hpow2]
    have hc0 : cmin ≤ d + colCount c0 R := by
      have := hcmin 0 (by simp); simpa using this
    have hc_rest : ∀ i < ds.length, cmin ≤ ds.getD i 0 + colCount (c0 + 1 + i) R := by
      intro i hi
      have := hcmin (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      have hidx : c0 + (i + 1) = c0 + 1 + i := by omega
      rwa [← hidx]
    have hsum_step : sumColCount R c0 (ds.length + 1) = colCount c0 R + sumColCount R (c0 + 1) ds.length := rfl
    simp only [List.length_cons] at hle
    rw [hsum_step] at hle
    cases hle_d : Nat.ble cmin d
    · dsimp only
      have hlt : d < cmin := nat_ble_false_iff.mp hle_d
      have hneed_le : cmin - d ≤ colCount c0 R := by omega
      have hrem_ok : Nat.ble (Nat.sub cmin d) rem = true :=
        Nat.ble_eq.mpr (by have := colCount_le_length c0 R; change cmin - d ≤ rem; omega)
      have hhas : hasAtLeastBits (2 ^ c0) (Nat.sub cmin d) sub = true :=
        hasAtLeastBits_true_of_le c0 (cmin - d) sub (Nat.le_trans hneed_le (colCount_le_colCountSub c0 sub R hnd hsub))
      rw [hrem_ok, hhas]
      exact ih (c0 + 1) (Nat.add def0 (Nat.sub cmin d)) hc_rest (by change def0 + (cmin - d) + _ ≤ _; omega)
    · dsimp only
      exact ih (c0 + 1) def0 hc_rest (by omega)

theorem addMaskDegs_spec (m : Nat) :
    ∀ (c0 : Nat) (cdeg : List Nat),
      (addMaskDegs m (2 ^ c0) cdeg).length = cdeg.length ∧
      (∀ i < cdeg.length, (addMaskDegs m (2 ^ c0) cdeg).getD i 0 = cdeg.getD i 0 + (if m.testBit (c0 + i) then 1 else 0)) := by
  intro c0 cdeg
  induction cdeg generalizing c0 with
  | nil => exact ⟨rfl, fun _ h => by simp at h⟩
  | cons d ds ih =>
    have hpow2 : Nat.add (2 ^ c0) (2 ^ c0) = 2 ^ (c0 + 1) := by change 2 ^ c0 + 2 ^ c0 = _; rw [Nat.pow_succ]; omega
    have ⟨hlen, hget⟩ := ih (c0 + 1)
    refine ⟨by unfold addMaskDegs; rw [hpow2]; simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [addMaskDegs, List.getD_cons_zero, Nat.add_zero]
      have htb := land_two_pow_ne_zero m c0
      cases hbit : m.testBit c0
      · rw [hbit] at htb
        have h0 : Nat.beq (Nat.land m (2 ^ c0)) 0 = true := by
          cases hq : Nat.beq (Nat.land m (2 ^ c0)) 0
          · have hne : (m &&& 2 ^ c0) ≠ 0 := by intro he; change Nat.land m (2 ^ c0) = 0 at he; rw [he] at hq; simp at hq
            have : ((m &&& 2 ^ c0) != 0) = true := bne_iff_ne.mpr hne
            rw [this] at htb; contradiction
          · rfl
        rw [h0]; simp
      · rw [hbit] at htb
        have h1 : Nat.beq (Nat.land m (2 ^ c0)) 0 = false := by
          cases hq : Nat.beq (Nat.land m (2 ^ c0)) 0
          · rfl
          · have he : (m &&& 2 ^ c0) = 0 := Nat.beq_eq.mp hq
            rw [he] at htb; simp at htb
        rw [h1]; rfl
    | succ i' =>
      simp only [addMaskDegs, hpow2, List.getD_cons_succ]
      have h := hget i' (by simp at hi; omega)
      have hidx : c0 + 1 + i' = c0 + (i' + 1) := by omega
      rwa [hidx] at h

theorem colDegsGo_spec (rows : List Nat) :
    ∀ (c0 n : Nat),
      (colDegsGo rows c0 n).length = n ∧
      (∀ i < n, (colDegsGo rows c0 n).getD i 0 = colCount (c0 + i) rows) := by
  intro c0 n
  induction n generalizing c0 with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ k ih =>
    have ⟨hlen, hget⟩ := ih (c0 + 1)
    refine ⟨by simp [colDegsGo, hlen], ?_⟩
    intro i hi
    cases i with
    | zero => simp [colDegsGo]
    | succ i' =>
      simp only [colDegsGo, List.getD_cons_succ]
      have h := hget i' (by omega)
      have hidx : c0 + 1 + i' = c0 + (i' + 1) := by omega
      rwa [hidx] at h

theorem hasAtLeastLen_eq (k : Nat) (L : List (Nat × Nat)) :
    hasAtLeastLen k L = Nat.ble k L.length := by
  induction k generalizing L with
  | zero => simp [hasAtLeastLen]
  | succ k ih =>
    cases L with
    | nil => rfl
    | cons _ xs =>
      simp only [hasAtLeastLen, List.length_cons, ih]
      cases h : Nat.ble k xs.length
      · have hlt := nat_ble_false_iff.mp h
        exact (nat_ble_false_iff.mpr (by omega)).symm
      · have hle := Nat.ble_eq.mp h
        exact (Nat.ble_eq.mpr (by omega)).symm

theorem poolRefute0_sound {b maxT6 : Nat} :
    ∀ (rem remE usedT6 : Nat) (sub : List (Nat × Nat)),
      SortedDescW sub →
      (∀ p ∈ sub, p.1 = countBitsBelow p.2 b) →
      poolRefute0 maxT6 rem remE usedT6 sub = true →
      ∀ (R : List Nat),
        R.length = rem →
        sumPop b R = remE →
        usedT6 + sumT6 b R ≤ maxT6 →
        (∀ m ∈ R, m < 2 ^ b ∧ 3 ≤ countBitsBelow m b) →
        R.Pairwise (fun x y => pop2Ok (x &&& y) = true) →
        (∀ m ∈ R, (countBitsBelow m b, m) ∈ sub) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro remE usedT6 sub _ _ hchk R hlen hsum _ _ _ _
    cases R with
    | nil => unfold poolRefute0 at hchk; simp [sumPop] at hsum; have := Nat.ble_eq.mp hchk; omega
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro remE usedT6 sub hs hsub_w hchk R hlen hsum ht6 hR_ok hpw hsub
    unfold poolRefute0 at hchk
    have h1 : Nat.ble (Nat.add usedT6 (minT6 (Nat.add rem 1) remE)) maxT6 = true := by
      have hm := minT6_le_sumT6 (b := b) (remE := remE) (by omega : remE ≤ sumPop b R)
      rw [hlen] at hm; exact Nat.ble_eq.mpr (by change usedT6 + minT6 (rem + 1) remE ≤ maxT6; omega)
    rw [h1] at hchk
    have hnd := nodup_of_pairwise_compat (fun m hm => (hR_ok m hm).1) (fun m hm => (hR_ok m hm).2) hpw
    have ⟨hlen_le, hsum_le⟩ := nodup_sub_le_takeSum hnd hs hsub
    have h2 : hasAtLeastLen (Nat.add rem 1) sub = true := by
      rw [hasAtLeastLen_eq]; exact Nat.ble_eq.mpr (by change rem + 1 ≤ sub.length; omega)
    rw [h2] at hchk
    have h3 : Nat.ble remE (takeSum (Nat.add rem 1) sub) = true := Nat.ble_eq.mpr (by rw [hlen, hsum] at hsum_le; exact hsum_le)
    rw [h3] at hchk
    clear h1 h2 h3 hlen_le hsum_le
    suffices hloop : ∀ (sub' : List (Nat × Nat)),
        SortedDescW sub' →
        (∀ p ∈ sub', p.1 = countBitsBelow p.2 b) →
        poolLoop0 maxT6 rem remE usedT6 (poolRefute0 maxT6 rem) sub' = true →
        (∀ m ∈ R, (countBitsBelow m b, m) ∈ sub') → False from
      hloop sub hs hsub_w hchk hsub
    intro sub'
    induction sub' with
    | nil =>
      intro _ _ _ hsub'
      cases R with
      | nil => simp at hlen
      | cons m _ => cases hsub' m (List.Mem.head _)
    | cons p rest ihsub =>
      intro hs' hsub_w' hchk' hsub'
      obtain ⟨mw, m0⟩ := p
      unfold poolLoop0 at hchk'
      have hcut : Nat.ble remE (Nat.mul mw (Nat.add rem 1)) = true := by
        have hle_all : ∀ x ∈ R, countBitsBelow x b ≤ mw := by
          intro x hx
          have hmx := hsub' x hx
          cases hmx with
          | head => exact Nat.le_refl _
          | tail _ ht => exact sortedDescW_ge_mem hs' ht
        have hle_sum := sumPop_le_mul hle_all
        rw [hlen, hsum] at hle_sum
        exact Nat.ble_eq.mpr (by change remE ≤ mw * (rem + 1); rw [Nat.mul_comm]; exact hle_sum)
      rw [hcut] at hchk'; dsimp only at hchk'
      cases hok_val : (match Nat.ble (Nat.add (Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))) (minT6 rem (Nat.sub remE mw))) maxT6 with
        | false => true
        | true => poolRefute0 maxT6 rem (Nat.sub remE mw) (Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))) (filterCompat m0 rest))
      · rw [hok_val] at hchk'; contradiction
      · rw [hok_val] at hchk'
        by_cases hm0 : m0 ∈ R
        · obtain ⟨R1, R2, heq, hnot1, hnot2⟩ := remove_nodup hnd hm0
          let R' := R1 ++ R2
          have hmw : mw = countBitsBelow m0 b := hsub_w' (mw, m0) (List.Mem.head _)
          have hlen' : R'.length = rem := by
            rw [heq] at hlen; simp [R', List.length_append] at hlen ⊢; omega
          have hsum' : sumPop b R' = remE - mw := by
            rw [heq, sumPop_append] at hsum; simp [sumPop] at hsum
            rw [sumPop_append]; omega
          have ht6' : usedT6 + mw * (mw - 1) * (mw - 2) + sumT6 b R' ≤ maxT6 := by
            rw [heq, sumT6_append] at ht6; simp [sumT6] at ht6
            rw [sumT6_append]; rw [hmw]; omega
          have hpw_split : R'.Pairwise (fun x y => pop2Ok (x &&& y) = true) ∧
                           (∀ y ∈ R', pop2Ok (y &&& m0) = true) := by
            rw [heq] at hpw
            exact pairwise_remove (fun x y h => by rw [Nat.and_comm]; exact h) hpw
          have hcut2 : Nat.ble (Nat.add (Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))) (minT6 rem (Nat.sub remE mw))) maxT6 = true := by
            have hm := minT6_le_sumT6 (b := b) (remE := remE - mw) (by omega : remE - mw ≤ sumPop b R')
            rw [hlen'] at hm
            exact Nat.ble_eq.mpr (by change usedT6 + mw * (mw - 1) * (mw - 2) + minT6 rem (remE - mw) ≤ maxT6; omega)
          rw [hcut2] at hok_val
          have hsub'' : ∀ x ∈ R', (countBitsBelow x b, x) ∈ filterCompat m0 rest := by
            intro x hx
            rw [mem_filterCompat]
            have hxR : x ∈ R := by
              rw [heq]; simp only [R', List.mem_append] at hx
              rcases hx with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.Mem.tail _ h2)
            have hne : x ≠ m0 := by
              intro h; subst h; simp only [R', List.mem_append] at hx
              rcases hx with h1 | h2
              · exact hnot1 h1
              · exact hnot2 h2
            have hmem_rest : (countBitsBelow x b, x) ∈ rest := by
              cases hsub' x hxR with
              | head => exact absurd rfl hne
              | tail _ ht => exact ht
            exact ⟨hmem_rest, hpw_split.2 x hx⟩
          have hR'_ok : ∀ x ∈ R', x < 2 ^ b ∧ 3 ≤ countBitsBelow x b := by
            intro x hx
            apply hR_ok x
            rw [heq]; simp only [R', List.mem_append] at hx
            rcases hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.Mem.tail _ h2)
          exact ih (remE - mw) (usedT6 + mw * (mw - 1) * (mw - 2)) (filterCompat m0 rest)
            (sortedDescW_filterCompat (sortedDescW_tail hs'))
            (fun q hq => hsub_w' q (List.Mem.tail _ (mem_filterCompat.mp hq).1))
            hok_val R' hlen' hsum' ht6' hR'_ok hpw_split.1 hsub''
        · have hsub'' : ∀ x ∈ R, (countBitsBelow x b, x) ∈ rest := by
            intro x hx
            cases hsub' x hx with
            | head => exact absurd hx hm0
            | tail _ ht => exact ht
          exact ihsub (sortedDescW_tail hs') (fun q hq => hsub_w' q (List.Mem.tail _ hq)) hchk' hsub''

theorem poolRefute_sound {b cmin maxT6 : Nat} :
    ∀ (rem remE usedT6 : Nat) (cdeg : List Nat) (sub : List (Nat × Nat)),
      cdeg.length = b →
      SortedDescW sub →
      (∀ p ∈ sub, p.1 = countBitsBelow p.2 b) →
      poolRefute cmin maxT6 rem remE usedT6 cdeg sub = true →
      ∀ (R : List Nat),
        R.length = rem →
        sumPop b R = remE →
        usedT6 + sumT6 b R ≤ maxT6 →
        (∀ c < b, cmin ≤ cdeg.getD c 0 + colCount c R) →
        (∀ m ∈ R, m < 2 ^ b ∧ 3 ≤ countBitsBelow m b) →
        R.Pairwise (fun x y => pop2Ok (x &&& y) = true) →
        (∀ m ∈ R, (countBitsBelow m b, m) ∈ sub) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro remE usedT6 cdeg sub _ _ _ hchk R hlen hsum _ _ _ _ _
    cases R with
    | nil =>
      unfold poolRefute at hchk; simp [sumPop] at hsum; have := Nat.ble_eq.mp hchk; omega
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro remE usedT6 cdeg sub hcdeg_len hs hsub_w hchk R hlen hsum ht6 hcmin hR_ok hpw hsub
    unfold poolRefute at hchk
    have h1 : Nat.ble (Nat.add usedT6 (minT6 (Nat.add rem 1) remE)) maxT6 = true := by
      have hm := minT6_le_sumT6 (b := b) (remE := remE) (by omega : remE ≤ sumPop b R)
      rw [hlen] at hm; exact Nat.ble_eq.mpr (by change usedT6 + minT6 (rem + 1) remE ≤ maxT6; omega)
    rw [h1] at hchk
    have hnd := nodup_of_pairwise_compat (fun m hm => (hR_ok m hm).1) (fun m hm => (hR_ok m hm).2) hpw
    have ⟨hlen_le, hsum_le⟩ := nodup_sub_le_takeSum hnd hs hsub
    have h2 : hasAtLeastLen (Nat.add rem 1) sub = true := by
      rw [hasAtLeastLen_eq]; exact Nat.ble_eq.mpr (by change rem + 1 ≤ sub.length; omega)
    rw [h2] at hchk
    have h3 : Nat.ble remE (takeSum (Nat.add rem 1) sub) = true := Nat.ble_eq.mpr (by rw [hlen, hsum] at hsum_le; exact hsum_le)
    rw [h3] at hchk
    have hcp : colPrune cmin (Nat.add rem 1) remE sub 1 cdeg 0 = false := by
      change colPrune cmin (rem + 1) remE sub (2 ^ 0) cdeg 0 = false
      apply colPrune_false (b := b) hnd hlen hsub 0 cdeg 0
      · intro i hi; rw [Nat.zero_add]; exact hcmin i (by omega)
      · rw [Nat.zero_add, hcdeg_len, sumColCount_eq_sumPop, hsum]; exact Nat.le_refl _
    rw [hcp] at hchk
    clear h1 h2 h3 hlen_le hsum_le hcp
    suffices hloop : ∀ (sub' : List (Nat × Nat)),
        SortedDescW sub' →
        (∀ p ∈ sub', p.1 = countBitsBelow p.2 b) →
        poolLoop maxT6 rem remE usedT6 cdeg (poolRefute cmin maxT6 rem) sub' = true →
        (∀ m ∈ R, (countBitsBelow m b, m) ∈ sub') → False from
      hloop sub hs hsub_w hchk hsub
    intro sub'
    induction sub' with
    | nil =>
      intro _ _ _ hsub'
      cases R with
      | nil => simp at hlen
      | cons m _ => cases hsub' m (List.Mem.head _)
    | cons p rest ihsub =>
      intro hs' hsub_w' hchk' hsub'
      obtain ⟨mw, m0⟩ := p
      unfold poolLoop at hchk'
      have hcut : Nat.ble remE (Nat.mul mw (Nat.add rem 1)) = true := by
        have hle_all : ∀ x ∈ R, countBitsBelow x b ≤ mw := by
          intro x hx
          have hmx := hsub' x hx
          cases hmx with
          | head => exact Nat.le_refl _
          | tail _ ht => exact sortedDescW_ge_mem hs' ht
        have hle_sum := sumPop_le_mul hle_all
        rw [hlen, hsum] at hle_sum
        exact Nat.ble_eq.mpr (by change remE ≤ mw * (rem + 1); rw [Nat.mul_comm]; exact hle_sum)
      rw [hcut] at hchk'; dsimp only at hchk'
      cases hok_val : (match Nat.ble (Nat.add (Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))) (minT6 rem (Nat.sub remE mw))) maxT6 with
        | false => true
        | true => poolRefute cmin maxT6 rem (Nat.sub remE mw) (Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))) (addMaskDegs m0 1 cdeg) (filterCompat m0 rest))
      · rw [hok_val] at hchk'; contradiction
      · rw [hok_val] at hchk'
        by_cases hm0 : m0 ∈ R
        · obtain ⟨R1, R2, heq, hnot1, hnot2⟩ := remove_nodup hnd hm0
          let R' := R1 ++ R2
          have hmw : mw = countBitsBelow m0 b := hsub_w' (mw, m0) (List.Mem.head _)
          have hlen' : R'.length = rem := by
            rw [heq] at hlen; simp [R', List.length_append] at hlen ⊢; omega
          have hsum' : sumPop b R' = remE - mw := by
            rw [heq, sumPop_append] at hsum; simp [sumPop] at hsum
            rw [sumPop_append]; omega
          have ht6' : usedT6 + mw * (mw - 1) * (mw - 2) + sumT6 b R' ≤ maxT6 := by
            rw [heq, sumT6_append] at ht6; simp [sumT6] at ht6
            rw [sumT6_append]; rw [hmw]; omega
          have hpw_split : R'.Pairwise (fun x y => pop2Ok (x &&& y) = true) ∧
                           (∀ y ∈ R', pop2Ok (y &&& m0) = true) := by
            rw [heq] at hpw
            exact pairwise_remove (fun x y h => by rw [Nat.and_comm]; exact h) hpw
          have hcut2 : Nat.ble (Nat.add (Nat.add usedT6 (Nat.mul (Nat.mul mw (Nat.sub mw 1)) (Nat.sub mw 2))) (minT6 rem (Nat.sub remE mw))) maxT6 = true := by
            have hm := minT6_le_sumT6 (b := b) (remE := remE - mw) (by omega : remE - mw ≤ sumPop b R')
            rw [hlen'] at hm
            exact Nat.ble_eq.mpr (by change usedT6 + mw * (mw - 1) * (mw - 2) + minT6 rem (remE - mw) ≤ maxT6; omega)
          rw [hcut2] at hok_val
          have hsub'' : ∀ x ∈ R', (countBitsBelow x b, x) ∈ filterCompat m0 rest := by
            intro x hx
            rw [mem_filterCompat]
            have hxR : x ∈ R := by
              rw [heq]; simp only [R', List.mem_append] at hx
              rcases hx with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.Mem.tail _ h2)
            have hne : x ≠ m0 := by
              intro h; subst h; simp only [R', List.mem_append] at hx
              rcases hx with h1 | h2
              · exact hnot1 h1
              · exact hnot2 h2
            have hmem_rest : (countBitsBelow x b, x) ∈ rest := by
              cases hsub' x hxR with
              | head => exact absurd rfl hne
              | tail _ ht => exact ht
            exact ⟨hmem_rest, hpw_split.2 x hx⟩
          have hR'_ok : ∀ x ∈ R', x < 2 ^ b ∧ 3 ≤ countBitsBelow x b := by
            intro x hx
            apply hR_ok x
            rw [heq]; simp only [R', List.mem_append] at hx
            rcases hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.Mem.tail _ h2)
          have ⟨hadd_len, hadd_get⟩ := addMaskDegs_spec m0 0 cdeg
          have hcmin' : ∀ c < b, cmin ≤ (addMaskDegs m0 1 cdeg).getD c 0 + colCount c R' := by
            intro c hcb
            have hg := hadd_get c (by omega)
            rw [Nat.zero_add] at hg
            have hcc : colCount c R = (if m0.testBit c then 1 else 0) + colCount c R' := by
              rw [heq, colCount_append, colCount_append]; simp only [colCount]; omega
            have hc0 := hcmin c hcb
            change cmin ≤ (addMaskDegs m0 (2 ^ 0) cdeg).getD c 0 + colCount c R'
            omega
          exact ih (remE - mw) (usedT6 + mw * (mw - 1) * (mw - 2)) (addMaskDegs m0 1 cdeg) (filterCompat m0 rest)
            (by change (addMaskDegs m0 (2 ^ 0) cdeg).length = b; omega)
            (sortedDescW_filterCompat (sortedDescW_tail hs'))
            (fun q hq => hsub_w' q (List.Mem.tail _ (mem_filterCompat.mp hq).1))
            hok_val R' hlen' hsum' ht6' hcmin' hR'_ok hpw_split.1 hsub''
        · have hsub'' : ∀ x ∈ R, (countBitsBelow x b, x) ∈ rest := by
            intro x hx
            cases hsub' x hx with
            | head => exact absurd hx hm0
            | tail _ ht => exact ht
          exact ihsub (sortedDescW_tail hs') (fun q hq => hsub_w' q (List.Mem.tail _ hq)) hchk' hsub''

theorem countBitsBelow_add_eq {m acc b k : Nat} (hbk : b ≤ k)
    (heq : ∀ c, b ≤ c → m.testBit c = acc.testBit c) :
    countBitsBelow m k + countBitsBelow acc b = countBitsBelow acc k + countBitsBelow m b := by
  induction k with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; rfl
  | succ k ih =>
    by_cases hkeq : k + 1 = b
    · rw [hkeq]; exact Nat.add_comm _ _
    · have hle : b ≤ k := by omega
      have ih' := ih hle
      change (countBitsBelow m k + (if m.testBit k then 1 else 0)) + countBitsBelow acc b =
             (countBitsBelow acc k + (if acc.testBit k then 1 else 0)) + countBitsBelow m b
      rw [heq k hle]; omega

theorem countBitsBelow_eq_zero_of_false {x b : Nat} (h : ∀ c < b, x.testBit c = false) :
    countBitsBelow x b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih =>
    unfold countBitsBelow; rw [h k (by omega), ih (fun c hc => h c (by omega))]; rfl

theorem countBitsBelow_le_self (x b : Nat) : countBitsBelow x b ≤ b := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold countBitsBelow
    cases h : x.testBit k <;> simp <;> omega

/-- Soundness of `genCompatAux`. -/
theorem genCompatAux_spec {rows : List Nat} {wOrig : Nat} {checkPrev : Bool} {prevM : Nat}
    (b0 : Nat) :
    ∀ (b w acc : Nat), b ≤ b0 →
      acc < 2 ^ b0 → (∀ c < b, acc.testBit c = false) →
      countBitsBelow acc b0 + w = wOrig →
      (∀ p ∈ genCompatAux rows wOrig checkPrev prevM b w acc, p.1 = wOrig ∧ countBitsBelow p.2 b0 = wOrig) ∧
      (∀ m : Nat, m < 2 ^ b0 → (∀ c, b ≤ c → m.testBit c = acc.testBit c) →
        countBitsBelow m b0 = wOrig → allCompat m rows = true →
        (checkPrev = true → m < prevM) → (wOrig, m) ∈ genCompatAux rows wOrig checkPrev prevM b w acc) := by
  intro b
  induction b with
  | zero =>
    intro w acc _ hacc_lt _ hacc_w
    cases w with
    | zero =>
      unfold genCompatAux
      cases hcp : checkPrev
      · refine ⟨by intro p hp; simp at hp; rw [hp]; exact ⟨rfl, by omega⟩, ?_⟩
        intro m hm_lt heq _ _ _
        have hmeq : m = acc := eq_of_testBit_lt hm_lt hacc_lt (fun c _ => heq c (Nat.zero_le c))
        subst hmeq; simp
      · cases hble_p : Nat.ble prevM acc
        · refine ⟨by intro p hp; simp at hp; rw [hp]; exact ⟨rfl, by omega⟩, ?_⟩
          intro m hm_lt heq _ _ _
          have hmeq : m = acc := eq_of_testBit_lt hm_lt hacc_lt (fun c _ => heq c (Nat.zero_le c))
          subst hmeq; simp
        · refine ⟨by simp, ?_⟩
          intro m hm_lt heq _ _ hlt_prev
          have hmeq : m = acc := eq_of_testBit_lt hm_lt hacc_lt (fun c _ => heq c (Nat.zero_le c))
          subst hmeq
          have hge := Nat.ble_eq.mp hble_p
          have := hlt_prev rfl; omega
    | succ w' =>
      unfold genCompatAux
      refine ⟨by simp, ?_⟩
      intro m hm_lt heq hmw _ _
      have hmeq : m = acc := eq_of_testBit_lt hm_lt hacc_lt (fun c _ => heq c (Nat.zero_le c))
      subst hmeq; omega
  | succ b ih =>
    intro w acc hble hacc_lt hlo hacc_w
    unfold genCompatAux
    have hb_lt : b < b0 := by omega
    have hpow_lt : (1 <<< b) < 2 ^ b0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hb_lt
    have hbit_shift : ∀ c, (1 <<< b).testBit c = decide (b = c) := by
      intro c; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    have hacc1_lt : (acc ||| (1 <<< b)) < 2 ^ b0 := lor_lt_two_pow hacc_lt hpow_lt
    have hacc1_cnt : countBitsBelow (acc ||| (1 <<< b)) b0 = countBitsBelow acc b0 + 1 := by
      have h1 : ∀ k, countBitsBelow (acc ||| (1 <<< b)) k =
                     countBitsBelow acc k + (if b < k then 1 else 0) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          change countBitsBelow (acc ||| (1 <<< b)) k + (if (acc ||| (1 <<< b)).testBit k then 1 else 0) =
                 (countBitsBelow acc k + (if acc.testBit k then 1 else 0)) + (if b < k + 1 then 1 else 0)
          rw [Nat.testBit_or, hbit_shift, ihk]
          by_cases hbk : b = k
          · subst hbk; rw [hlo b (by omega)]; simp
          · by_cases hlt' : b < k
            · have hlt1 : b < k + 1 := by omega
              simp [hbk, hlt', hlt1]; omega
            · have hnot : ¬ (b < k + 1) := by omega
              simp [hbk, hlt', hnot]
      rw [h1 b0]; simp [hb_lt]
    constructor
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp1 | hp0
      · cases w with
        | zero => cases hp1
        | succ w' =>
          dsimp only at hp1
          cases hc1 : allCompat (Nat.lor acc (Nat.shiftLeft 1 b)) rows
          · rw [hc1] at hp1; cases hp1
          · rw [hc1] at hp1
            exact (ih w' (acc ||| (1 <<< b)) (by omega) hacc1_lt
              (fun c hc => by rw [Nat.testBit_or, hbit_shift, hlo c (by omega)]; simp; omega)
              (by omega)).1 p hp1
      · cases hbw : Nat.ble w b
        · rw [hbw] at hp0; cases hp0
        · rw [hbw] at hp0
          exact (ih w acc (by omega) hacc_lt (fun c hc => hlo c (by omega)) hacc_w).1 p hp0
    · intro m hm_lt hm_eq hmw hm_compat hm_prev
      rw [List.mem_append]
      cases hmb : m.testBit b
      · right
        have hEq_b : ∀ c, b ≤ c → m.testBit c = acc.testBit c := by
          intro c hc; by_cases hcb : c = b
          · rw [hcb, hmb, hlo b (by omega)]
          · exact hm_eq c (by omega)
        have hadd := countBitsBelow_add_eq (m := m) (acc := acc) (b := b) (k := b0) (by omega) hEq_b
        have hacc_b0 := countBitsBelow_eq_zero_of_false (x := acc) (b := b) (fun c hc => hlo c (by omega))
        have hle_b := countBitsBelow_le_self m b
        have hbw : Nat.ble w b = true := Nat.ble_eq.mpr (by omega)
        rw [hbw]
        exact (ih w acc (by omega) hacc_lt (fun c hc => hlo c (by omega)) hacc_w).2 m hm_lt hEq_b hmw hm_compat hm_prev
      · left
        have hadd := countBitsBelow_add_eq (m := m) (acc := acc) (b := b + 1) (k := b0) hble hm_eq
        have hacc_b1 := countBitsBelow_eq_zero_of_false (x := acc) (b := b + 1) hlo
        have hm_b1 : 1 ≤ countBitsBelow m (b + 1) := by unfold countBitsBelow; rw [hmb]; simp
        cases w with
        | zero => omega
        | succ w' =>
          have hacc1_sub : ∀ c < b0, (acc ||| (1 <<< b)).testBit c = true → m.testBit c = true := by
            intro c hc hbit
            rw [Nat.testBit_or, hbit_shift, Bool.or_eq_true] at hbit
            rcases hbit with ha | hb'
            · by_cases hcb : b + 1 ≤ c
              · rw [hm_eq c hcb]; exact ha
              · rw [hlo c (by omega)] at ha; contradiction
            · have hce : b = c := of_decide_eq_true hb'
              subst hce; exact hmb
          have hacc1_compat : allCompat (Nat.lor acc (Nat.shiftLeft 1 b)) rows = true :=
            allCompat_mono_sub hacc1_lt hm_lt hacc1_sub hm_compat
          dsimp only; rw [hacc1_compat]
          refine (ih w' (acc ||| (1 <<< b)) (by omega) hacc1_lt
            (fun c hc => by rw [Nat.testBit_or, hbit_shift, hlo c (by omega)]; simp; omega)
            (by omega)).2 m hm_lt ?_ hmw hm_compat hm_prev
          intro c hc
          rw [Nat.testBit_or, hbit_shift]
          by_cases hcb : c = b
          · subst hcb; simp [hmb]
          · have hne : b ≠ c := by omega
            simp only [hne, decide_false, Bool.or_false]
            exact hm_eq c (by omega)

theorem sortedDescW_genCompatAux {rows : List Nat} {wOrig : Nat} {checkPrev : Bool} {prevM b w acc : Nat}
    (hall : ∀ p ∈ genCompatAux rows wOrig checkPrev prevM b w acc, p.1 = wOrig) :
    SortedDescW (genCompatAux rows wOrig checkPrev prevM b w acc) := by
  generalize hL : genCompatAux rows wOrig checkPrev prevM b w acc = L at hall ⊢
  clear hL
  induction L with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons a2 rest' =>
      have h1 := hall a (List.Mem.head _)
      have h2 := hall a2 (List.Mem.tail _ (List.Mem.head _))
      exact ⟨by rw [h1, h2]; exact Nat.le_refl _, ih (fun p hp => hall p (List.Mem.tail _ hp))⟩

theorem buildPool_spec {b dmin wHi prevW prevM : Nat} {hasPrev : Bool} {rows : List Nat} :
    SortedDescW (buildPool b dmin wHi prevW prevM hasPrev rows) ∧
    (∀ p ∈ buildPool b dmin wHi prevW prevM hasPrev rows, p.1 = countBitsBelow p.2 b) ∧
    (∀ m : Nat, m < 2 ^ b → dmin ≤ countBitsBelow m b → countBitsBelow m b ≤ wHi →
      allCompat m rows = true →
      (hasPrev = true → countBitsBelow m b = prevW → m < prevM) →
      (countBitsBelow m b, m) ∈ buildPool b dmin wHi prevW prevM hasPrev rows) := by
  unfold buildPool
  by_cases hge : wHi ≥ dmin
  · simp only [hge, ite_true]
    suffices hgo : ∀ (w fuel : Nat), dmin ≤ w → w - dmin + 1 ≤ fuel →
        SortedDescW (buildPoolGo b dmin prevW prevM hasPrev rows w fuel) ∧
        (∀ p ∈ buildPoolGo b dmin prevW prevM hasPrev rows w fuel, p.1 = countBitsBelow p.2 b ∧ p.1 ≤ w) ∧
        (∀ m : Nat, m < 2 ^ b → dmin ≤ countBitsBelow m b → countBitsBelow m b ≤ w →
          allCompat m rows = true →
          (hasPrev = true → countBitsBelow m b = prevW → m < prevM) →
          (countBitsBelow m b, m) ∈ buildPoolGo b dmin prevW prevM hasPrev rows w fuel) by
      have ⟨h1, h2, h3⟩ := hgo wHi (wHi - dmin + 1) hge (Nat.le_refl _)
      exact ⟨h1, fun p hp => (h2 p hp).1, h3⟩
    intro w fuel
    induction fuel generalizing w with
    | zero => intro _ hfl; omega
    | succ f ih =>
      intro hwd hfl
      unfold buildPoolGo
      have hspec := genCompatAux_spec (rows := rows) (wOrig := w) (checkPrev := hasPrev && w == prevW) (prevM := prevM)
        b b w 0 (Nat.le_refl b) (Nat.pow_pos (by decide))
        (fun _ _ => Nat.zero_testBit _) (by simp [countBitsBelow_zero])
      have hs1 : SortedDescW (genCompatAux rows w (hasPrev && w == prevW) prevM b w 0) :=
        sortedDescW_genCompatAux (fun p hp => (hspec.1 p hp).1)
      by_cases hgt : w > dmin
      · simp only [hgt, ite_true]
        have ⟨hs2, hw2, hmem2⟩ := ih (w - 1) (by omega) (by omega)
        refine ⟨sortedDescW_append hs1 hs2 (fun p hp q hq => by rw [(hspec.1 p hp).1]; have := (hw2 q hq).2; omega), ?_, ?_⟩
        · intro p hp; rw [List.mem_append] at hp
          rcases hp with hp1 | hp2
          · have ⟨ha, hb'⟩ := hspec.1 p hp1; exact ⟨by omega, by omega⟩
          · have ⟨ha, hb'⟩ := hw2 p hp2; exact ⟨ha, by omega⟩
        · intro m hm_lt hdm hmw hm_c hm_p
          rw [List.mem_append]
          by_cases heqw : countBitsBelow m b = w
          · left
            rw [heqw]
            refine hspec.2 m hm_lt (fun c hc => by
              have : m.testBit c = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) hc))
              rw [this, Nat.zero_testBit]) heqw hm_c ?_
            intro hchk
            rw [Bool.and_eq_true, beq_iff_eq] at hchk
            exact hm_p hchk.1 (heqw.trans hchk.2)
          · right
            exact hmem2 m hm_lt hdm (by omega) hm_c hm_p
      · simp only [hgt, ite_false, List.append_nil]
        refine ⟨hs1, fun p hp => ⟨by have := hspec.1 p hp; omega, by have := hspec.1 p hp; omega⟩, ?_⟩
        intro m hm_lt hdm hmw hm_c hm_p
        have heqw : countBitsBelow m b = w := by omega
        rw [heqw]
        refine hspec.2 m hm_lt (fun c hc => by
          have : m.testBit c = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) hc))
          rw [this, Nat.zero_testBit]) heqw hm_c ?_
        intro hchk
        rw [Bool.and_eq_true, beq_iff_eq] at hchk
        exact hm_p hchk.1 (heqw.trans hchk.2)
  · simp only [hge, ite_false]
    exact ⟨trivial, by simp, fun m _ h1 h2 _ _ => by omega⟩

/-! ## Section 5: Contiguous Intervals, `swapBits`, `canonMask`, and `symRefute` Soundness -/

/-- `Contig hi cls`: `cls` partitions `[0, hi)` into adjacent nonempty intervals in descending order. -/
def Contig : Nat → List (Nat × Nat) → Prop
  | hi, [] => hi = 0
  | hi, (lo, len) :: rest => 0 < len ∧ hi = lo + len ∧ Contig lo rest

theorem contig_mem_le {hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls)
    {p : Nat × Nat} (hp : p ∈ cls) : p.1 + p.2 ≤ hi := by
  induction cls generalizing hi with
  | nil => cases hp
  | cons r rs ih =>
    obtain ⟨_, hhi, hrs⟩ := hc
    cases hp with
    | head => omega
    | tail _ hm => have := ih hrs hm; omega

theorem contig_mem_disj {hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls)
    {p q : Nat × Nat} (hp : p ∈ cls) (hq : q ∈ cls) (hne : p ≠ q) :
    p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
  induction cls generalizing hi with
  | nil => cases hp
  | cons r rs ih =>
    obtain ⟨_, hhi, hrs⟩ := hc
    cases hp with
    | head =>
      cases hq with
      | head => exact absurd rfl hne
      | tail _ hq' => exact Or.inr (contig_mem_le hrs hq')
    | tail _ hp' =>
      cases hq with
      | head => exact Or.inl (contig_mem_le hrs hp')
      | tail _ hq' => exact ih hrs hp' hq'

theorem contig_locate {hi c : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls) (hlt : c < hi) :
    ∃ p ∈ cls, p.1 ≤ c ∧ c < p.1 + p.2 := by
  induction cls generalizing hi with
  | nil => rw [hc] at hlt; omega
  | cons p rest ih =>
    obtain ⟨lo, len⟩ := p; obtain ⟨_, hhi, hrest⟩ := hc
    by_cases hge : lo ≤ c
    · exact ⟨(lo, len), List.Mem.head _, hge, by omega⟩
    · obtain ⟨q, hq, h1, h2⟩ := ih hrest (by omega)
      exact ⟨q, List.Mem.tail _ hq, h1, h2⟩

/-- Every placed row `r ∈ rows` is constant on every interval `(lo, len) ∈ cls`. -/
def Respects (rows : List Nat) (cls : List (Nat × Nat)) : Prop :=
  ∀ r ∈ rows, ∀ p ∈ cls, ∀ c1 c2, p.1 ≤ c1 → c1 < p.1 + p.2 → p.1 ≤ c2 → c2 < p.1 + p.2 →
    r.testBit c1 = r.testBit c2

/-- Swap bit positions `c1` and `c2` in a natural number `m`. -/
def swapBits (c1 c2 m : Nat) : Nat :=
  if m.testBit c1 == m.testBit c2 then m
  else m ^^^ ((1 <<< c1) ||| (1 <<< c2))

theorem testBit_swapBits {c1 c2 m c : Nat} (hne : c1 ≠ c2) :
    (swapBits c1 c2 m).testBit c =
    if c = c1 then m.testBit c2 else if c = c2 then m.testBit c1 else m.testBit c := by
  unfold swapBits
  have h1 : (1 <<< c1).testBit c = decide (c1 = c) := by rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  have h2 : (1 <<< c2).testBit c = decide (c2 = c) := by rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases heq : m.testBit c1 = m.testBit c2
  · simp only [heq, beq_self_eq_true, ite_true]
    by_cases hc1 : c = c1
    · subst hc1; simp [heq]
    · by_cases hc2 : c = c2
      · subst hc2; simp [hc1]
      · simp [hc1, hc2]
  · have hbf : (m.testBit c1 == m.testBit c2) = false := by
      cases h1' : m.testBit c1 <;> cases h2' : m.testBit c2 <;> simp_all
    simp only [hbf, Bool.false_eq_true, ite_false]
    rw [Nat.testBit_xor, Nat.testBit_or, h1, h2]
    by_cases hc1 : c = c1
    · subst hc1; simp only [ite_true, decide_true, Bool.true_or]
      cases h1' : m.testBit c <;> cases h2' : m.testBit c2 <;> simp_all
    · by_cases hc2 : c = c2
      · subst hc2
        have hne1 : c1 ≠ c := hne
        simp only [hc1, ite_false, ite_true, hne1, decide_false, decide_true, Bool.false_or]
        cases h1' : m.testBit c1 <;> cases h2' : m.testBit c <;> simp_all
      · have hne1 : c1 ≠ c := Ne.symm hc1
        have hne2 : c2 ≠ c := Ne.symm hc2
        simp [hc1, hc2, hne1, hne2]

theorem swapBits_self_eq {c1 c2 m : Nat} (h : m.testBit c1 = m.testBit c2) :
    swapBits c1 c2 m = m := by
  unfold swapBits; simp [h]

theorem swapBits_lt_two_pow {c1 c2 m b : Nat} (h1 : c1 < b) (h2 : c2 < b) (hm : m < 2 ^ b) :
    swapBits c1 c2 m < 2 ^ b := by
  unfold swapBits
  split
  · exact hm
  · apply Nat.xor_lt_two_pow hm
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) h1
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) h2

theorem swapBits_and {c1 c2 x y b : Nat} (hne : c1 ≠ c2) (h1 : c1 < b) (h2 : c2 < b)
    (hx : x < 2 ^ b) (_hy : y < 2 ^ b) :
    swapBits c1 c2 x &&& swapBits c1 c2 y = swapBits c1 c2 (x &&& y) := by
  apply eq_of_testBit_lt (land_lt_two_pow (swapBits_lt_two_pow h1 h2 hx))
    (swapBits_lt_two_pow h1 h2 (land_lt_two_pow hx))
  intro c _
  rw [Nat.testBit_and, testBit_swapBits hne, testBit_swapBits hne, testBit_swapBits hne]
  by_cases hc1 : c = c1
  · subst hc1; simp [Nat.testBit_and]
  · by_cases hc2 : c = c2
    · subst hc2; simp [hc1, Nat.testBit_and]
    · simp [hc1, hc2, Nat.testBit_and]

theorem countBitsBelow_swapBits {c1 c2 m b : Nat} (hne : c1 ≠ c2) (h1 : c1 < b) (h2 : c2 < b) :
    countBitsBelow (swapBits c1 c2 m) b = countBitsBelow m b := by
  rw [← sumFin_testBit_eq_countBitsBelow, ← sumFin_testBit_eq_countBitsBelow]
  let f : Fin b → Nat := fun c => if m.testBit c.val then 1 else 0
  let g : Fin b → Nat := fun c => if (swapBits c1 c2 m).testBit c.val then 1 else 0
  have hfg : ∀ c : Fin b, g c =
      if c.val = c1 then f ⟨c2, h2⟩ else if c.val = c2 then f ⟨c1, h1⟩ else f c := by
    intro c; dsimp only [g, f]; rw [testBit_swapBits hne]
    by_cases hc1 : c.val = c1
    · simp only [hc1, ite_true]
    · by_cases hc2 : c.val = c2
      · simp only [hc2, Ne.symm hne, ite_false, ite_true]
      · simp only [hc1, hc2, ite_false]
  have s1 := sumFin_split g ⟨c1, h1⟩
  have s2 := sumFin_split (fun c : Fin b => if decide (c.val ≠ c1) then g c else 0) ⟨c2, h2⟩
  have t1 := sumFin_split f ⟨c1, h1⟩
  have t2 := sumFin_split (fun c : Fin b => if decide (c.val ≠ c1) then f c else 0) ⟨c2, h2⟩
  have hrest : sumFin (fun c : Fin b => if decide (c.val ≠ c2) then (if decide (c.val ≠ c1) then g c else 0) else 0) =
               sumFin (fun c : Fin b => if decide (c.val ≠ c2) then (if decide (c.val ≠ c1) then f c else 0) else 0) := by
    apply sumFin_congr; intro c
    by_cases hc2 : c.val = c2
    · simp [hc2]
    · by_cases hc1 : c.val = c1
      · simp [hc1]
      · simp [hc1, hc2, hfg c]
  have hg1 : g ⟨c1, h1⟩ = f ⟨c2, h2⟩ := by rw [hfg]; simp
  have hg2 : g ⟨c2, h2⟩ = f ⟨c1, h1⟩ := by rw [hfg]; simp [Ne.symm hne]
  have hne21 : decide (c2 ≠ c1) = true := decide_eq_true (Ne.symm hne)
  simp only [hne21, ite_true] at s2 t2
  change sumFin g = sumFin f
  rw [s1, s2, t1, t2, hg1, hg2, hrest]; omega

theorem lt_swapBits_up {c1 c2 m : Nat} (hlt : c1 < c2)
    (hb1 : m.testBit c1 = true) (hb2 : m.testBit c2 = false) :
    m < swapBits c1 c2 m := by
  have hne : c1 ≠ c2 := by omega
  suffices hbit_lt : ∀ (a b k : Nat), a.testBit k = false → b.testBit k = true →
      (∀ j, k < j → a.testBit j = b.testBit j) → a < b by
    apply hbit_lt m (swapBits c1 c2 m) c2 hb2
    · rw [testBit_swapBits hne]; simp [Ne.symm hne, hb1]
    · intro j hj; rw [testBit_swapBits hne]; simp [show j ≠ c1 by omega, show j ≠ c2 by omega]
  intro a b k
  induction k generalizing a b with
  | zero =>
    intro ha0 hb0 hhi
    have hdiv : a / 2 = b / 2 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact hhi (j + 1) (by omega)
    have ha_mod : a % 2 = 0 := by rw [Nat.testBit_zero] at ha0; simp at ha0; omega
    have hb_mod : b % 2 = 1 := by rw [Nat.testBit_zero] at hb0; simp at hb0; omega
    omega
  | succ k ih =>
    intro ha hb hhi
    have hdiv_lt : a / 2 < b / 2 := by
      apply ih (a / 2) (b / 2)
      · rw [Nat.testBit_div_two]; exact ha
      · rw [Nat.testBit_div_two]; exact hb
      · intro j hj; rw [Nat.testBit_div_two, Nat.testBit_div_two]; exact hhi (j + 1) (by omega)
    omega

def countBitsIn (m lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countBitsIn m lo len + (if m.testBit (lo + len) then 1 else 0)

theorem countBitsIn_le (m lo len : Nat) : countBitsIn m lo len ≤ len := by
  induction len with
  | zero => exact Nat.le_refl 0
  | succ k ih => unfold countBitsIn; cases m.testBit (lo + k) <;> simp <;> omega

theorem countBitsIn_add (m lo l1 l2 : Nat) :
    countBitsIn m lo (l1 + l2) = countBitsIn m lo l1 + countBitsIn m (lo + l1) l2 := by
  induction l2 with
  | zero => simp [countBitsIn]
  | succ k ih =>
    change countBitsIn m lo (l1 + k) + (if m.testBit (lo + (l1 + k)) then 1 else 0) =
           countBitsIn m lo l1 + (countBitsIn m (lo + l1) k + (if m.testBit (lo + l1 + k) then 1 else 0))
    rw [ih, Nat.add_assoc, Nat.add_assoc]

theorem countBitsIn_zero_eq (m n : Nat) : countBitsIn m 0 n = countBitsBelow m n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold countBitsIn countBitsBelow; simp [ih]

theorem countBitsIn_swapBits_in {c1 c2 m lo len : Nat} (hne : c1 ≠ c2)
    (h1 : lo ≤ c1 ∧ c1 < lo + len) (h2 : lo ≤ c2 ∧ c2 < lo + len) :
    countBitsIn (swapBits c1 c2 m) lo len = countBitsIn m lo len := by
  have hsplit1 : countBitsBelow (swapBits c1 c2 m) (lo + len) =
                 countBitsBelow (swapBits c1 c2 m) lo + countBitsIn (swapBits c1 c2 m) lo len := by
    rw [← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, Nat.zero_add]
  have hsplit2 : countBitsBelow m (lo + len) =
                 countBitsBelow m lo + countBitsIn m lo len := by
    rw [← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, Nat.zero_add]
  have htot := countBitsBelow_swapBits (m := m) (b := lo + len) hne h1.2 h2.2
  have hbot : countBitsBelow (swapBits c1 c2 m) lo = countBitsBelow m lo := by
    apply countBitsBelow_congr; intro c hc
    rw [testBit_swapBits hne]; simp [show c ≠ c1 by omega, show c ≠ c2 by omega]
  omega

theorem countBitsIn_swapBits_out {c1 c2 m lo len : Nat} (hne : c1 ≠ c2)
    (h1 : c1 < lo ∨ lo + len ≤ c1) (h2 : c2 < lo ∨ lo + len ≤ c2) :
    countBitsIn (swapBits c1 c2 m) lo len = countBitsIn m lo len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    unfold countBitsIn
    have h1' : c1 < lo ∨ lo + k ≤ c1 := by omega
    have h2' : c2 < lo ∨ lo + k ≤ c2 := by omega
    rw [ih h1' h2', testBit_swapBits hne]
    simp [show lo + k ≠ c1 by omega, show lo + k ≠ c2 by omega]

def canonMask (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (lo, len) :: rest => topBits lo len (countBitsIn m lo len) ||| canonMask m rest

theorem testBit_topBits {lo len k c : Nat} (hk : k ≤ len) :
    (topBits lo len k).testBit c = decide (lo + len - k ≤ c ∧ c < lo + len) := by
  unfold topBits
  rw [Nat.testBit_shiftLeft]
  by_cases hge : lo + len - k ≤ c
  · simp only [hge, decide_true, Bool.true_and]
    have hpow : (1 <<< k) - 1 = 2 ^ k - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow, Nat.testBit_two_pow_sub_one]
    by_cases hlt : c < lo + len <;> simp <;> omega
  · simp [hge]

theorem topBits_lt_two_pow {lo len k b : Nat} (hk : k ≤ len) (hle : lo + len ≤ b) :
    topBits lo len k < 2 ^ b := by
  unfold topBits
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : 2 ^ k - 1 < 2 ^ k := by have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
  have h2 : (2 ^ k - 1) * 2 ^ (lo + len - k) < 2 ^ k * 2 ^ (lo + len - k) :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
  rw [← Nat.pow_add] at h2
  have h3 : 2 ^ (k + (lo + len - k)) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem canonMask_lt_two_pow {m hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls) :
    canonMask m cls < 2 ^ hi := by
  induction cls generalizing hi with
  | nil => rw [hc]; simp [canonMask]
  | cons p rest ih =>
    obtain ⟨lo, len⟩ := p
    obtain ⟨_, hhi, hrest⟩ := hc
    unfold canonMask
    apply lor_lt_two_pow
    · exact topBits_lt_two_pow (countBitsIn_le m lo len) (by omega)
    · exact Nat.lt_of_lt_of_le (ih hrest) (Nat.pow_le_pow_right (by decide) (by omega))

theorem testBit_canonMask {m hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls) :
    (∀ c, hi ≤ c → (canonMask m cls).testBit c = false) ∧
    (∀ p ∈ cls, ∀ c, p.1 ≤ c → c < p.1 + p.2 →
      (canonMask m cls).testBit c = decide (p.1 + p.2 - countBitsIn m p.1 p.2 ≤ c)) := by
  induction cls generalizing hi with
  | nil =>
    refine ⟨fun _ _ => Nat.zero_testBit _, by simp⟩
  | cons p rest ih =>
    obtain ⟨lo, len⟩ := p
    obtain ⟨_, hhi, hrest⟩ := hc
    have ⟨ih_hi, ih_in⟩ := ih hrest
    constructor
    · intro c hge
      unfold canonMask; rw [Nat.testBit_or, testBit_topBits (countBitsIn_le m lo len), ih_hi c (by omega)]
      simp; omega
    · intro q hq c hc1 hc2
      unfold canonMask; rw [Nat.testBit_or, testBit_topBits (countBitsIn_le m lo len)]
      cases hq with
      | head =>
        rw [ih_hi c hc1]; simp [hc2]
      | tail _ hmem =>
        have hq_le : q.1 + q.2 ≤ lo := contig_mem_le hrest hmem
        have hnot : ¬ (lo + len - countBitsIn m lo len ≤ c ∧ c < lo + len) := by
          have := countBitsIn_le m lo len; omega
        simp only [hnot, decide_false, Bool.false_or]
        exact ih_in q hmem c hc1 hc2

theorem canonMask_swapBits_in {hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls)
    {p : Nat × Nat} (hp : p ∈ cls) {c1 c2 y : Nat} (hne : c1 ≠ c2)
    (h1 : p.1 ≤ c1 ∧ c1 < p.1 + p.2) (h2 : p.1 ≤ c2 ∧ c2 < p.1 + p.2) :
    canonMask (swapBits c1 c2 y) cls = canonMask y cls := by
  suffices hall : ∀ q ∈ cls, countBitsIn (swapBits c1 c2 y) q.1 q.2 = countBitsIn y q.1 q.2 by
    clear hc hp h1 h2
    induction cls with
    | nil => rfl
    | cons q qs ih => unfold canonMask; rw [hall q (List.Mem.head _), ih (fun r hr => hall r (List.Mem.tail _ hr))]
  intro q hq
  by_cases hqeq : q = p
  · rw [hqeq]; exact countBitsIn_swapBits_in hne h1 h2
  · have hdisj := contig_mem_disj hc hp hq (Ne.symm hqeq)
    exact countBitsIn_swapBits_out hne (by omega) (by omega)

theorem exists_upward_swap_of_ne_canon {hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls)
    {x : Nat} (hx_lt : x < 2 ^ hi) (hne : x ≠ canonMask x cls) :
    ∃ p ∈ cls, ∃ c1 c2, p.1 ≤ c1 ∧ c1 < c2 ∧ c2 < p.1 + p.2 ∧ x.testBit c1 = true ∧ x.testBit c2 = false := by
  have hdiff : ∃ c < hi, x.testBit c ≠ (canonMask x cls).testBit c := by
    apply Classical.byContradiction; intro hno
    apply hne; apply eq_of_testBit_lt hx_lt (canonMask_lt_two_pow hc)
    intro c hc'; exact Classical.byContradiction (fun hne' => hno ⟨c, hc', hne'⟩)
  obtain ⟨cd, hcd_lt, hcd_ne⟩ := hdiff
  obtain ⟨⟨lo, len⟩, hp_mem, hcd1, hcd2⟩ := contig_locate hc hcd_lt
  let k := countBitsIn x lo len
  have hk_le : k ≤ len := countBitsIn_le x lo len
  have hsplit_k : countBitsIn x lo (len - k) + countBitsIn x (lo + (len - k)) k = k := by
    have := countBitsIn_add x lo (len - k) k
    have heq_len : len - k + k = len := by omega
    rw [heq_len] at this; exact this.symm
  have htop : countBitsIn x (lo + (len - k)) k < k := by
    by_cases hall : countBitsIn x (lo + (len - k)) k = k
    · exfalso
      have hbot0 : countBitsIn x lo (len - k) = 0 := by omega
      have hzero : ∀ c, lo ≤ c → c < lo + (len - k) → x.testBit c = false := by
        have hgen : ∀ l, countBitsIn x lo l = 0 → ∀ c, lo ≤ c → c < lo + l → x.testBit c = false := by
          intro l; induction l with
          | zero => intro _ _ _ _; omega
          | succ l ihl =>
            intro hz c h1 h2; unfold countBitsIn at hz
            by_cases hce : c = lo + l
            · subst hce; cases hb : x.testBit (lo + l); · rfl
              · rw [hb] at hz; simp at hz
            · exact ihl (by cases hb : x.testBit (lo + l) <;> rw [hb] at hz <;> simp at hz <;> omega) c h1 (by omega)
        exact hgen (len - k) hbot0
      have hone : ∀ c, lo + (len - k) ≤ c → c < lo + len → x.testBit c = true := by
        have hgen : ∀ a l, countBitsIn x a l = l → ∀ c, a ≤ c → c < a + l → x.testBit c = true := by
          intro a l; induction l with
          | zero => intro _ _ _ _; omega
          | succ l ihl =>
            intro hfull c h1 h2; unfold countBitsIn at hfull
            have hle := countBitsIn_le x a l
            by_cases hce : c = a + l
            · subst hce; cases hb : x.testBit (a + l); · rw [hb] at hfull; simp at hfull; omega
              · rfl
            · exact ihl (by cases hb : x.testBit (a + l) <;> rw [hb] at hfull <;> simp at hfull <;> omega) c h1 (by omega)
        exact fun c h1 h2 => hgen (lo + (len - k)) k hall c h1 (by omega)
      have hcm := (testBit_canonMask (m := x) hc).2 (lo, len) hp_mem cd hcd1 hcd2
      by_cases hhi' : lo + len - k ≤ cd
      · rw [hone cd (by omega) hcd2, hcm] at hcd_ne; simp [k, hhi'] at hcd_ne
      · rw [hzero cd hcd1 (by omega), hcm] at hcd_ne; simp [k, hhi'] at hcd_ne
    · have := countBitsIn_le x (lo + (len - k)) k; omega
  have hbot_pos : 1 ≤ countBitsIn x lo (len - k) := by omega
  have hex1 : ∃ c1, lo ≤ c1 ∧ c1 < lo + (len - k) ∧ x.testBit c1 = true := by
    have hgen : ∀ l, 1 ≤ countBitsIn x lo l → ∃ c1, lo ≤ c1 ∧ c1 < lo + l ∧ x.testBit c1 = true := by
      intro l; induction l with
      | zero => simp [countBitsIn]
      | succ l ihl =>
        intro hpos; unfold countBitsIn at hpos
        cases hb : x.testBit (lo + l)
        · rw [hb] at hpos; simp at hpos; obtain ⟨c1, h1, h2, h3⟩ := ihl hpos; exact ⟨c1, h1, by omega, h3⟩
        · exact ⟨lo + l, by omega, by omega, hb⟩
    exact hgen (len - k) hbot_pos
  have hex2 : ∃ c2, lo + (len - k) ≤ c2 ∧ c2 < lo + len ∧ x.testBit c2 = false := by
    have hgen : ∀ a l, countBitsIn x a l < l → ∃ c2, a ≤ c2 ∧ c2 < a + l ∧ x.testBit c2 = false := by
      intro a l; induction l with
      | zero => intro h; omega
      | succ l ihl =>
        intro hlt'; unfold countBitsIn at hlt'
        cases hb : x.testBit (a + l)
        · exact ⟨a + l, by omega, by omega, hb⟩
        · rw [hb] at hlt'; simp at hlt'; obtain ⟨c2, h1, h2, h3⟩ := ihl (by omega); exact ⟨c2, h1, by omega, h3⟩
    obtain ⟨c2, h1, h2, h3⟩ := hgen (lo + (len - k)) k htop; exact ⟨c2, h1, by omega, h3⟩
  obtain ⟨c1, hc1a, hc1b, hb1⟩ := hex1
  obtain ⟨c2, hc2a, hc2b, hb2⟩ := hex2
  exact ⟨(lo, len), hp_mem, c1, c2, hc1a, by omega, hc2b, hb1, hb2⟩

theorem colCount_swapBits {c1 c2 : Nat} (hne : c1 ≠ c2) (c : Nat) (R : List Nat) :
    colCount c (R.map (swapBits c1 c2)) =
    colCount (if c = c1 then c2 else if c = c2 then c1 else c) R := by
  induction R with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, colCount, testBit_swapBits hne, ih]
    by_cases h1 : c = c1
    · simp [h1]
    · by_cases h2 : c = c2
      · simp [h2, hne.symm]
      · simp [h1, h2]

theorem colCount_eq_of_testBit_eq {c1 c2 : Nat} {rows : List Nat}
    (h : ∀ r ∈ rows, r.testBit c1 = r.testBit c2) :
    colCount c1 rows = colCount c2 rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold colCount
    rw [h r (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem exists_canon_perm_of_list {hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls)
    {rows : List Nat} (hrows_lt : ∀ r ∈ rows, r < 2 ^ hi) (hresp : Respects rows cls)
    {R : List Nat} (hR_lt : ∀ x ∈ R, x < 2 ^ hi)
    (r0 : Nat) (hr0 : r0 ∈ R) :
    ∃ (R' : List Nat),
      R'.length = R.length ∧
      sumPop hi R' = sumPop hi R ∧
      sumT6 hi R' = sumT6 hi R ∧
      (∀ x ∈ R', x < 2 ^ hi) ∧
      (∀ x ∈ R', ∃ y ∈ R, countBitsBelow x hi = countBitsBelow y hi ∧ canonMask x cls = canonMask y cls) ∧
      (∀ y ∈ R, ∃ x ∈ R', countBitsBelow x hi = countBitsBelow y hi ∧ canonMask x cls = canonMask y cls) ∧
      (R.Pairwise (fun x y => pop2Ok (x &&& y) = true) → R'.Pairwise (fun x y => pop2Ok (x &&& y) = true)) ∧
      ((∀ x ∈ R, allCompat x rows = true) → (∀ x ∈ R', allCompat x rows = true)) ∧
      (∀ cmin, (∀ c < hi, cmin ≤ colCount c rows + colCount c R) → (∀ c < hi, cmin ≤ colCount c rows + colCount c R')) ∧
      canonMask r0 cls ∈ R' := by
  have hmain : ∀ (fuel : Nat) (R : List Nat) (r0 : Nat),
      2 ^ hi - r0 ≤ fuel → (∀ x ∈ R, x < 2 ^ hi) → r0 ∈ R →
      ∃ (R' : List Nat),
        R'.length = R.length ∧ sumPop hi R' = sumPop hi R ∧ sumT6 hi R' = sumT6 hi R ∧
        (∀ x ∈ R', x < 2 ^ hi) ∧
        (∀ x ∈ R', ∃ y ∈ R, countBitsBelow x hi = countBitsBelow y hi ∧ canonMask x cls = canonMask y cls) ∧
        (∀ y ∈ R, ∃ x ∈ R', countBitsBelow x hi = countBitsBelow y hi ∧ canonMask x cls = canonMask y cls) ∧
        (R.Pairwise (fun x y => pop2Ok (x &&& y) = true) → R'.Pairwise (fun x y => pop2Ok (x &&& y) = true)) ∧
        ((∀ x ∈ R, allCompat x rows = true) → (∀ x ∈ R', allCompat x rows = true)) ∧
        (∀ cmin, (∀ c < hi, cmin ≤ colCount c rows + colCount c R) → (∀ c < hi, cmin ≤ colCount c rows + colCount c R')) ∧
        canonMask r0 cls ∈ R' := by
    intro fuel; induction fuel with
    | zero => intro R r0 hfl hR_lt hr0; have := hR_lt r0 hr0; omega
    | succ fuel ih =>
      intro R r0 hfl hR_lt hr0
      by_cases heq : r0 = canonMask r0 cls
      · exact ⟨R, rfl, rfl, rfl, hR_lt,
          fun x hx => ⟨x, hx, rfl, rfl⟩, fun y hy => ⟨y, hy, rfl, rfl⟩, id, id, fun _ h => h, heq ▸ hr0⟩
      · obtain ⟨⟨lo, len⟩, hp_mem, c1, c2, hc1, hc12, hc2, hb1, hb2⟩ :=
          exists_upward_swap_of_ne_canon hc (hR_lt r0 hr0) heq
        have hne : c1 ≠ c2 := by omega
        have hp_le_hi : lo + len ≤ hi := contig_mem_le hc hp_mem
        have hc1_lt : c1 < hi := by omega
        have hc2_lt : c2 < hi := by omega
        let R1 := R.map (swapBits c1 c2)
        let r1 := swapBits c1 c2 r0
        have hr0_lt_r1 : r0 < r1 := lt_swapBits_up hc12 hb1 hb2
        have hR1_lt : ∀ x ∈ R1, x < 2 ^ hi := by
          intro x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
          exact swapBits_lt_two_pow hc1_lt hc2_lt (hR_lt y hy)
        have hcanon_eq : ∀ y, canonMask (swapBits c1 c2 y) cls = canonMask y cls :=
          fun y => canonMask_swapBits_in hc hp_mem hne ⟨hc1, by omega⟩ ⟨by omega, hc2⟩
        have hsum1 : sumPop hi R1 = sumPop hi R := by
          change sumPop hi (R.map (swapBits c1 c2)) = sumPop hi R
          clear ih hr0 hR_lt hR1_lt R1
          induction R with
          | nil => rfl
          | cons y ys ihy => simp only [List.map_cons, sumPop, countBitsBelow_swapBits hne hc1_lt hc2_lt, ihy]
        have ht6_1 : sumT6 hi R1 = sumT6 hi R := by
          change sumT6 hi (R.map (swapBits c1 c2)) = sumT6 hi R
          clear ih hr0 hR_lt hR1_lt R1 hsum1
          induction R with
          | nil => rfl
          | cons y ys ihy => simp only [List.map_cons, sumT6, countBitsBelow_swapBits hne hc1_lt hc2_lt, ihy]
        have hpw1 : R.Pairwise (fun x y => pop2Ok (x &&& y) = true) →
                    R1.Pairwise (fun x y => pop2Ok (x &&& y) = true) := by
          change R.Pairwise (fun x y => pop2Ok (x &&& y) = true) →
                 (R.map (swapBits c1 c2)).Pairwise (fun x y => pop2Ok (x &&& y) = true)
          intro hpw
          clear ih hr0 hR1_lt R1 hsum1 ht6_1 hcanon_eq
          induction R with
          | nil => exact List.Pairwise.nil
          | cons a as iha =>
            have ⟨ha_pw, has_pw⟩ := List.pairwise_cons.mp hpw
            simp only [List.map_cons]
            refine List.pairwise_cons.mpr ⟨?_, iha (fun x hx => hR_lt x (List.Mem.tail _ hx)) has_pw⟩
            intro y hy; rw [List.mem_map] at hy; obtain ⟨b, hb, rfl⟩ := hy
            have hha := hR_lt a (List.Mem.head _); have hhb := hR_lt b (List.Mem.tail _ hb)
            rw [swapBits_and hne hc1_lt hc2_lt hha hhb]
            have hle2 := countBitsBelow_of_pop2Ok (land_lt_two_pow hha) (ha_pw b hb)
            rw [← countBitsBelow_swapBits hne hc1_lt hc2_lt] at hle2
            exact pop2Ok_of_countBitsBelow (swapBits_lt_two_pow hc1_lt hc2_lt (land_lt_two_pow hha)) hle2
        have hcompat1 : (∀ x ∈ R, allCompat x rows = true) → (∀ x ∈ R1, allCompat x rows = true) := by
          intro hall x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
          apply allCompat_of_forall; intro r hr
          have hr_fix : swapBits c1 c2 r = r :=
            swapBits_self_eq (hresp r hr (lo, len) hp_mem c1 c2 hc1 (by omega) (by omega) hc2)
          have hy_ok : pop2Ok (y &&& r) = true := allCompat_mem (hall y hy) hr
          have hhy := hR_lt y hy; have hhr := hrows_lt r hr
          have hle2 := countBitsBelow_of_pop2Ok (land_lt_two_pow hhy) hy_ok
          rw [← countBitsBelow_swapBits hne hc1_lt hc2_lt] at hle2
          have heq_and : swapBits c1 c2 y &&& r = swapBits c1 c2 (y &&& r) := by
            conv => lhs; rw [← hr_fix]
            exact swapBits_and hne hc1_lt hc2_lt hhy hhr
          rw [heq_and]
          exact pop2Ok_of_countBitsBelow (swapBits_lt_two_pow hc1_lt hc2_lt (land_lt_two_pow hhy)) hle2
        have hcol1 : ∀ cmin, (∀ c < hi, cmin ≤ colCount c rows + colCount c R) →
                             (∀ c < hi, cmin ≤ colCount c rows + colCount c R1) := by
          intro cmin hcmin c hchi
          have hrows_eq : colCount c1 rows = colCount c2 rows :=
            colCount_eq_of_testBit_eq (fun r hr => hresp r hr (lo, len) hp_mem c1 c2 hc1 (by omega) (by omega) hc2)
          have hsw := colCount_swapBits hne c R
          change cmin ≤ colCount c rows + colCount c (R.map (swapBits c1 c2))
          rw [hsw]
          by_cases h1 : c = c1
          · subst h1; simp only [ite_true]; rw [hrows_eq]; exact hcmin c2 hc2_lt
          · by_cases h2 : c = c2
            · subst h2; simp only [h1, ite_false, ite_true]; rw [← hrows_eq]; exact hcmin c1 hc1_lt
            · simp only [h1, h2, ite_false]; exact hcmin c hchi
        have hr1_mem : r1 ∈ R1 := List.mem_map.mpr ⟨r0, hr0, rfl⟩
        have hfl1 : 2 ^ hi - r1 ≤ fuel := by have := hR1_lt r1 hr1_mem; omega
        obtain ⟨R', hlen', hsum', ht6', hlt', hfor', hrev', hpw', hcomp', hcol', hcm'⟩ := ih R1 r1 hfl1 hR1_lt hr1_mem
        refine ⟨R', by rw [hlen', List.length_map], by rw [hsum', hsum1], by rw [ht6', ht6_1], hlt', ?_, ?_,
          fun hpw => hpw' (hpw1 hpw), fun hc' => hcomp' (hcompat1 hc'), fun cmin h => hcol' cmin (hcol1 cmin h), ?_⟩
        · intro x hx; obtain ⟨z, hz, hcz, hcmz⟩ := hfor' x hx
          rw [List.mem_map] at hz; obtain ⟨y, hy, rfl⟩ := hz
          exact ⟨y, hy, by rw [hcz, countBitsBelow_swapBits hne hc1_lt hc2_lt], by rw [hcmz, hcanon_eq y]⟩
        · intro y hy; obtain ⟨x, hx, hcx, hcmx⟩ := hrev' (swapBits c1 c2 y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
          exact ⟨x, hx, by rw [hcx, countBitsBelow_swapBits hne hc1_lt hc2_lt], by rw [hcmx, hcanon_eq y]⟩
        · rw [← hcanon_eq r0]; exact hcm'
  exact hmain (2 ^ hi - r0) R r0 (Nat.le_refl _) hR_lt hr0

/-- Every `x < 2^hi` satisfies `x ≤ canonMask x cls`. -/
theorem le_canonMask {hi : Nat} {cls : List (Nat × Nat)} (hc : Contig hi cls) {x : Nat} (hx : x < 2 ^ hi) :
    x ≤ canonMask x cls := by
  suffices hgo : ∀ (fuel x : Nat), 2 ^ hi - x ≤ fuel → x < 2 ^ hi → x ≤ canonMask x cls from
    hgo (2 ^ hi - x) x (Nat.le_refl _) hx
  intro fuel; induction fuel with
  | zero => intro x hfl hlt; omega
  | succ f ih =>
    intro x hfl hlt
    by_cases heq : x = canonMask x cls
    · omega
    · obtain ⟨⟨lo, len⟩, hp_mem, c1, c2, hc1, hc12, hc2, hb1, hb2⟩ := exists_upward_swap_of_ne_canon hc hlt heq
      have hne : c1 ≠ c2 := by omega
      have hp_le_hi : lo + len ≤ hi := contig_mem_le hc hp_mem
      have hlt_sw := lt_swapBits_up hc12 hb1 hb2
      have hsw_lt := swapBits_lt_two_pow (by omega : c1 < hi) (by omega : c2 < hi) hlt
      have hcm_eq := canonMask_swapBits_in hc hp_mem hne (y := x) ⟨hc1, by omega⟩ ⟨by omega, hc2⟩
      have hle_next := ih (swapBits c1 c2 x) (by omega) hsw_lt
      rw [hcm_eq] at hle_next; omega

theorem splitInterval_contig {lo len k : Nat} (hlen : 0 < len) (hk : k ≤ len)
    {rest : List (Nat × Nat)} (hrest : Contig lo rest) :
    Contig (lo + len) (splitInterval lo len k ++ rest) := by
  unfold splitInterval
  by_cases hpos : k > 0
  · by_cases hlt : k < len
    · simp only [hpos, hlt, ite_true, List.cons_append, List.nil_append]
      exact ⟨hpos, by omega, by omega, by omega, hrest⟩
    · simp only [hpos, hlt, ite_true, ite_false, List.append_nil, List.cons_append, List.nil_append]
      have hkeq : k = len := by omega
      subst hkeq; exact ⟨hlen, by omega, by simpa using hrest⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.lt_irrefl, ite_false, hlen, ite_true, List.nil_append, List.cons_append, Nat.sub_zero]
    exact ⟨hlen, rfl, hrest⟩

theorem countBitsIn_canonMask_of_split {x hi : Nat} {cls ncls : List (Nat × Nat)}
    (hc : Contig hi cls) (hnc : Contig hi ncls)
    (href : ∀ p ∈ cls, ∀ q ∈ ncls, (p.1 ≤ q.1 ∧ q.1 + q.2 ≤ p.1 + p.2) ∨ (q.1 + q.2 ≤ p.1) ∨ (p.1 + p.2 ≤ q.1)) :
    canonMask (canonMask x ncls) cls = canonMask x cls := by
  have hcb : ∀ (m hi' : Nat) (L : List (Nat × Nat)), Contig hi' L →
      (∀ lo', (∃ a, (lo', a) ∈ L) ∨ lo' = hi' ∨ lo' = 0 → countBitsBelow (canonMask m L) lo' = countBitsBelow m lo') := by
    intro m hi' L
    induction L generalizing hi' with
    | nil =>
      intro hL lo' hlo'
      rcases hlo' with ⟨a, ha⟩ | h1 | h2
      · cases ha
      · rw [h1, hL]; rfl
      · rw [h2]; rfl
    | cons p rest ih =>
      intro hL
      obtain ⟨lo, len⟩ := p; obtain ⟨hlen, hhi', hrest⟩ := hL
      have ih' := ih lo hrest
      have htop_cnt : countBitsIn (canonMask m ((lo, len) :: rest)) lo len = countBitsIn m lo len := by
        have hL' : Contig hi' ((lo, len) :: rest) := ⟨hlen, hhi', hrest⟩
        have hspec := (testBit_canonMask (m := m) hL').2 (lo, len) (List.Mem.head _)
        let k := countBitsIn m lo len
        have hk : k ≤ len := countBitsIn_le m lo len
        have hgen : ∀ l ≤ len, countBitsIn (canonMask m ((lo, len) :: rest)) lo l = if l ≤ len - k then 0 else l - (len - k) := by
          intro l hl; induction l with
          | zero => simp [countBitsIn]
          | succ l ihl =>
            unfold countBitsIn
            rw [ihl (by omega), hspec (lo + l) (by omega) (by omega)]
            by_cases h1 : l + 1 ≤ len - k
            · have h2 : ¬ (lo + len - k ≤ lo + l) := by omega
              have h3 : l ≤ len - k := by omega
              simp [h1, h2, h3, k]
            · by_cases h2 : l ≤ len - k
              · have h3 : lo + len - k ≤ lo + l := by omega
                simp [h1, h2, h3, k]; omega
              · have h3 : lo + len - k ≤ lo + l := by omega
                simp [h1, h2, h3, k]; omega
        rw [hgen len (Nat.le_refl _)]
        by_cases h0 : len ≤ len - k
        · simp only [h0, ite_true]; omega
        · simp only [h0, ite_false]; omega
      have hbot_eq : ∀ lo' ≤ lo, countBitsBelow (canonMask m ((lo, len) :: rest)) lo' = countBitsBelow (canonMask m rest) lo' := by
        intro lo' hle; apply countBitsBelow_congr; intro c hc'
        change (topBits lo len (countBitsIn m lo len) ||| canonMask m rest).testBit c = (canonMask m rest).testBit c
        rw [Nat.testBit_or, testBit_topBits (countBitsIn_le m lo len)]
        have hnot : ¬ (lo + len - countBitsIn m lo len ≤ c ∧ c < lo + len) := by
          have := countBitsIn_le m lo len; omega
        simp only [hnot, decide_false, Bool.false_or]
      intro lo' hlo'
      rcases hlo' with ⟨a, ha⟩ | h1 | h2
      · cases ha with
        | head => rw [hbot_eq lo (Nat.le_refl _)]; exact ih' lo (Or.inr (Or.inl rfl))
        | tail _ hm =>
          have hle : lo' ≤ lo := by have := contig_mem_le hrest hm; omega
          rw [hbot_eq lo' hle]; exact ih' lo' (Or.inl ⟨a, hm⟩)
      · rw [h1, hhi', ← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, countBitsIn_add,
            Nat.zero_add, countBitsIn_zero_eq, countBitsIn_zero_eq, htop_cnt,
            hbot_eq lo (Nat.le_refl _), ih' lo (Or.inr (Or.inl rfl))]
      · rw [h2]; rfl
  have hend : ∀ (L : List (Nat × Nat)) (hi' e : Nat), Contig hi' L → e ≤ hi' → (∀ q ∈ L, q.1 + q.2 ≤ e ∨ e ≤ q.1) →
      (∃ a, (e, a) ∈ L) ∨ e = hi' ∨ e = 0 := by
    intro L; induction L with
    | nil => intro hi' e hL he _; rw [hL] at he; right; right; omega
    | cons q qs ih =>
      intro hi' e hL he hno
      obtain ⟨ql, qlen⟩ := q; obtain ⟨hqpos, hhi, hqs⟩ := hL
      rcases hno (ql, qlen) (List.Mem.head _) with hge | hle
      · right; left; omega
      · by_cases heq : e = ql
        · left; exact ⟨qlen, heq ▸ List.Mem.head _⟩
        · rcases ih ql e hqs (by omega) (fun r hr => hno r (List.Mem.tail _ hr)) with ⟨a, ha⟩ | h1 | h2
          · left; exact ⟨a, List.Mem.tail _ ha⟩
          · omega
          · right; right; exact h2
  have hmatch : ∀ p ∈ cls, countBitsIn (canonMask x ncls) p.1 p.2 = countBitsIn x p.1 p.2 := by
    intro p hp
    have hp_le : p.1 + p.2 ≤ hi := contig_mem_le hc hp
    have hno1 : ∀ q ∈ ncls, q.1 + q.2 ≤ p.1 ∨ p.1 ≤ q.1 := by
      intro q hq; rcases href p hp q hq with ⟨h1, _⟩ | h2 | h3 <;> omega
    have hno2 : ∀ q ∈ ncls, q.1 + q.2 ≤ p.1 + p.2 ∨ p.1 + p.2 ≤ q.1 := by
      intro q hq; rcases href p hp q hq with ⟨_, h2⟩ | h2 | h3 <;> omega
    have he1 := hcb x hi ncls hnc p.1 (hend ncls hi p.1 hnc (by omega) hno1)
    have he2 := hcb x hi ncls hnc (p.1 + p.2) (hend ncls hi (p.1 + p.2) hnc hp_le hno2)
    have hs1 : countBitsBelow (canonMask x ncls) (p.1 + p.2) =
               countBitsBelow (canonMask x ncls) p.1 + countBitsIn (canonMask x ncls) p.1 p.2 := by
      rw [← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, Nat.zero_add]
    have hs2 : countBitsBelow x (p.1 + p.2) =
               countBitsBelow x p.1 + countBitsIn x p.1 p.2 := by
      rw [← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, Nat.zero_add]
    omega
  clear hc hnc href hend hcb
  induction cls with
  | nil => rfl
  | cons p rest ih =>
    unfold canonMask
    rw [hmatch p (List.Mem.head _), ih (fun q hq => hmatch q (List.Mem.tail _ hq))]

theorem canonMask_refine_le {x hi : Nat} {cls ncls : List (Nat × Nat)}
    (hc : Contig hi cls) (hnc : Contig hi ncls)
    (href : ∀ p ∈ cls, ∀ q ∈ ncls, (p.1 ≤ q.1 ∧ q.1 + q.2 ≤ p.1 + p.2) ∨ (q.1 + q.2 ≤ p.1) ∨ (p.1 + p.2 ≤ q.1)) :
    canonMask x ncls ≤ canonMask x cls := by
  have hle := le_canonMask hc (canonMask_lt_two_pow hnc (m := x))
  rw [countBitsIn_canonMask_of_split hc hnc href] at hle
  exact hle

theorem genCanonK_mem {rows : List Nat} {lo len cur : Nat}
    {cont : Nat → Nat → List (Nat × Nat) → List (Nat × List (Nat × Nat))}
    {k0 fuel : Nat} {k : Nat} {res : Nat × List (Nat × Nat)}
    (hge : k0 ≤ k) (hlt : k < k0 + fuel)
    (hcompat : ∀ j, k0 ≤ j → j ≤ k → allCompat (cur ||| topBits lo len j) rows = true)
    (hres : res ∈ cont k (cur ||| topBits lo len k) (splitInterval lo len k)) :
    res ∈ genCanonK rows lo len cur cont k0 fuel := by
  induction fuel generalizing k0 with
  | zero => omega
  | succ f ih =>
    unfold genCanonK
    have hc0 := hcompat k0 (Nat.le_refl _) hge
    simp only [hc0, ite_true, List.mem_append]
    by_cases heq : k = k0
    · subst heq; exact Or.inl hres
    · exact Or.inr (ih (by omega) (by omega) (fun j h1 h2 => hcompat j (by omega) h2))

theorem genCanon_complete {b : Nat} {rows : List Nat} {prevW prevM w : Nat} {hasPrev : Bool}
    {m : Nat} (hm_lt : m < 2 ^ b) (hm_compat : allCompat m rows = true)
    (hm_prev : hasPrev = true → w = prevW → m < prevM) :
    ∀ (hi : Nat) (cls : List (Nat × Nat)) (remW cur : Nat),
      hi ≤ b → Contig hi cls → Respects rows cls →
      cur < 2 ^ b →
      (∀ c, hi ≤ c → c < b → cur.testBit c = m.testBit c) →
      (∀ c < hi, cur.testBit c = false) →
      remW = countBitsBelow m hi →
      (∀ c < hi, m.testBit c = (canonMask m cls).testBit c) →
      ∃ ncls,
        (m, ncls) ∈ genCanon rows prevW prevM hasPrev w cls remW cur ∧
        Contig hi ncls ∧
        Respects (m :: rows) ncls ∧
        (∀ p ∈ cls, ∀ q ∈ ncls, (p.1 ≤ q.1 ∧ q.1 + q.2 ≤ p.1 + p.2) ∨ (q.1 + q.2 ≤ p.1) ∨ (p.1 + p.2 ≤ q.1)) := by
  intro hi cls
  induction cls generalizing hi with
  | nil =>
    intro remW cur _ hc _ hcur_lt hcur_hi _ hremW _
    rw [hc] at hremW hcur_hi ⊢
    simp only [countBitsBelow] at hremW
    subst hremW
    have hmeq : m = cur := eq_of_testBit_lt hm_lt hcur_lt (fun c hcb => (hcur_hi c (Nat.zero_le c) hcb).symm)
    subst hmeq
    unfold genCanon
    have hnot : (hasPrev && w == prevW && m >= prevM) = false := by
      cases hp : hasPrev
      · simp
      · cases hw : (w == prevW)
        · simp
        · have := hm_prev hp (beq_iff_eq.mp hw); simp; omega
    simp only [hnot, Bool.false_eq_true, ite_false]
    exact ⟨[], List.Mem.head _, rfl, (fun _ _ _ hp => by cases hp), (fun _ hp => by cases hp)⟩
  | cons p rest ih =>
    obtain ⟨lo, len⟩ := p
    intro remW cur hhi_le hc hresp hcur_lt hcur_hi hcur_lo hremW hm_canon
    obtain ⟨hlen, hhi_eq, hrest⟩ := hc
    let k := countBitsIn m lo len
    have hk_le_len : k ≤ len := countBitsIn_le m lo len
    have hsplit_cnt : countBitsBelow m hi = countBitsBelow m lo + k := by
      rw [hhi_eq, ← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, Nat.zero_add]
    let nm := cur ||| topBits lo len k
    have hnm_lt : nm < 2 ^ b := lor_lt_two_pow hcur_lt (topBits_lt_two_pow hk_le_len (by omega))
    have hnm_hi : ∀ c, lo ≤ c → c < b → nm.testBit c = m.testBit c := by
      intro c hc1 hc2
      simp only [nm]; rw [Nat.testBit_or, testBit_topBits hk_le_len]
      by_cases hge_hi : hi ≤ c
      · have hnot : ¬ (lo + len - k ≤ c ∧ c < lo + len) := by omega
        simp only [hnot, decide_false, Bool.or_false]
        exact hcur_hi c hge_hi hc2
      · rw [hcur_lo c (by omega), Bool.false_or, hm_canon c (by omega)]
        have hc' : Contig hi ((lo, len) :: rest) := ⟨hlen, hhi_eq, hrest⟩
        rw [(testBit_canonMask (m := m) hc').2 (lo, len) (List.Mem.head _) c hc1 (by omega)]
        simp [k, show c < lo + len by omega]
    have hnm_lo : ∀ c < lo, nm.testBit c = false := by
      intro c hc'
      simp only [nm]; rw [Nat.testBit_or, testBit_topBits hk_le_len, hcur_lo c (by omega)]
      simp; omega
    have hm_canon_rest : ∀ c < lo, m.testBit c = (canonMask m rest).testBit c := by
      intro c hc'
      rw [hm_canon c (by omega)]
      change (topBits lo len k ||| canonMask m rest).testBit c = (canonMask m rest).testBit c
      rw [Nat.testBit_or, testBit_topBits hk_le_len]
      have hnot : ¬ (lo + len - k ≤ c ∧ c < lo + len) := by omega
      simp only [hnot, decide_false, Bool.false_or]
    have hresp_rest : Respects rows rest := fun r hr q hq => hresp r hr q (List.Mem.tail _ hq)
    obtain ⟨rcls, hrcls_mem, hrcls_c, hrcls_resp, hrcls_ref⟩ :=
      ih lo (remW - k) nm (by omega) hrest hresp_rest hnm_lt hnm_hi hnm_lo (by omega) hm_canon_rest
    let sp := splitInterval lo len k
    let ncls := sp ++ rcls
    refine ⟨ncls, ?_, ?_, ?_, ?_⟩
    · unfold genCanon
      have hmaxK : k < 0 + ((if len < remW then len else remW) + 1) := by split <;> omega
      apply genCanonK_mem (k := k) (Nat.zero_le k) hmaxK
      · intro j _ hj_le
        apply allCompat_mono_sub (lor_lt_two_pow hcur_lt (topBits_lt_two_pow (by omega : j ≤ len) (by omega))) hm_lt _ hm_compat
        intro c hcb hbit
        rw [Nat.testBit_or, testBit_topBits (by omega : j ≤ len), Bool.or_eq_true] at hbit
        rcases hbit with h1 | h2
        · by_cases hge : hi ≤ c
          · rw [← hcur_hi c hge hcb]; exact h1
          · rw [hcur_lo c (by omega)] at h1; contradiction
        · simp only [decide_eq_true_eq] at h2
          rw [← hnm_hi c (by omega) hcb]
          simp only [nm]; rw [Nat.testBit_or, testBit_topBits hk_le_len, Bool.or_eq_true]
          exact Or.inr (decide_eq_true ⟨by omega, h2.2⟩)
      · exact List.mem_map.mpr ⟨(m, rcls), hrcls_mem, rfl⟩
    · rw [hhi_eq]; exact splitInterval_contig hlen hk_le_len hrcls_c
    · intro r hr q hq c1 c2 hc1a hc1b hc2a hc2b
      rw [List.mem_append] at hq
      rcases hq with hq_sp | hq_r
      · have hq_sub : lo ≤ q.1 ∧ q.1 + q.2 ≤ lo + len := by
          unfold sp splitInterval at hq_sp; rw [List.mem_append] at hq_sp
          rcases hq_sp with h1 | h2
          · split at h1
            · simp at h1; rw [h1]; omega
            · cases h1
          · split at h2
            · simp at h2; rw [h2]; omega
            · cases h2
        cases hr with
        | head =>
          rw [← hnm_hi c1 (by omega) (by omega), ← hnm_hi c2 (by omega) (by omega)]
          simp only [nm]; rw [Nat.testBit_or, Nat.testBit_or, hcur_lo c1 (by omega), hcur_lo c2 (by omega),
                              Bool.false_or, Bool.false_or, testBit_topBits hk_le_len, testBit_topBits hk_le_len]
          unfold sp splitInterval at hq_sp; rw [List.mem_append] at hq_sp
          rcases hq_sp with h1 | h2
          · split at h1
            · simp at h1; rw [h1] at hc1a hc1b hc2a hc2b
              simp [show lo + len - k ≤ c1 by omega, show c1 < lo + len by omega,
                    show lo + len - k ≤ c2 by omega, show c2 < lo + len by omega]
            · cases h1
          · split at h2
            · simp at h2; rw [h2] at hc1a hc1b hc2a hc2b
              simp only [show ¬ (lo + len - k ≤ c1 ∧ c1 < lo + len) by omega,
                         show ¬ (lo + len - k ≤ c2 ∧ c2 < lo + len) by omega, decide_false]
            · cases h2
        | tail _ hr' =>
          exact hresp r hr' (lo, len) (List.Mem.head _) c1 c2 (by omega) (by omega) (by omega) (by omega)
      · exact hrcls_resp r hr q hq_r c1 c2 hc1a hc1b hc2a hc2b
    · intro p' hp' q hq
      have hrcls_le : ∀ z ∈ rcls, z.1 + z.2 ≤ lo := fun z hz => contig_mem_le hrcls_c hz
      have hrest_le : ∀ z ∈ rest, z.1 + z.2 ≤ lo := fun z hz => contig_mem_le hrest hz
      have hsp_sub : ∀ z ∈ sp, lo ≤ z.1 ∧ z.1 + z.2 ≤ lo + len := by
        intro z hz; unfold sp splitInterval at hz; rw [List.mem_append] at hz
        rcases hz with h1 | h2
        · split at h1
          · simp at h1; rw [h1]; omega
          · cases h1
        · split at h2
          · simp at h2; rw [h2]; omega
          · cases h2
      rw [List.mem_append] at hq
      cases hp' with
      | head =>
        rcases hq with hqs | hqr
        · exact Or.inl (hsp_sub q hqs)
        · exact Or.inr (Or.inl (hrcls_le q hqr))
      | tail _ hp_r =>
        rcases hq with hqs | hqr
        · have := hsp_sub q hqs; have := hrest_le p' hp_r; exact Or.inr (Or.inr (by omega))
        · exact hrcls_ref p' hp_r q hqr

theorem exists_max_by {α : Type} (key : α → Nat) {L : List α} (hne : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, key y ≤ key x := by
  induction L with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, List.Mem.head _, fun y hy => ?_⟩
      cases hy with
      | head => exact Nat.le_refl _
      | tail _ h => cases h
    | cons b bs =>
      obtain ⟨x, hx, hmax⟩ := ih (List.cons_ne_nil b bs)
      by_cases hle : key a ≤ key x
      · refine ⟨x, List.Mem.tail _ hx, fun y hy => ?_⟩
        cases hy with | head => exact hle | tail _ hy' => exact hmax y hy'
      · refine ⟨a, List.Mem.head _, fun y hy => ?_⟩
        cases hy with | head => exact Nat.le_refl _ | tail _ hy' => have := hmax y hy'; omega

theorem genCompatAcc_eq_append (rows : List Nat) (wOrig : Nat) (checkPrev : Bool) (prevM : Nat) :
    ∀ (b w acc : Nat) (tail : List (Nat × Nat)),
      genCompatAcc rows wOrig checkPrev prevM b w acc tail =
      genCompatAux rows wOrig checkPrev prevM b w acc ++ tail := by
  intro b
  induction b with
  | zero =>
    intro w acc tail
    cases w with
    | zero =>
      unfold genCompatAcc genCompatAux
      cases checkPrev
      · rfl
      · cases Nat.ble prevM acc <;> rfl
    | succ _ => rfl
  | succ b ih =>
    intro w acc tail
    unfold genCompatAcc genCompatAux
    cases hbw : Nat.ble w b
    · dsimp only
      cases w with
      | zero => simp
      | succ w' =>
        dsimp only
        cases allCompat (Nat.lor acc (Nat.shiftLeft 1 b)) rows
        · simp
        · simp [ih]
    · dsimp only
      rw [ih w acc tail]
      cases w with
      | zero => simp
      | succ w' =>
        dsimp only
        cases allCompat (Nat.lor acc (Nat.shiftLeft 1 b)) rows
        · simp
        · rw [ih w' (Nat.lor acc (Nat.shiftLeft 1 b)), List.append_assoc]

theorem buildPoolFast_eq (b dmin wHi prevW prevM : Nat) (hasPrev : Bool) (rows : List Nat) :
    buildPoolFast b dmin wHi prevW prevM hasPrev rows =
    buildPool b dmin wHi prevW prevM hasPrev rows := by
  have hgo : ∀ (w f : Nat),
      buildPoolGoFast b dmin prevW prevM hasPrev rows w f =
      buildPoolGo b dmin prevW prevM hasPrev rows w f := by
    intro w f
    induction f generalizing w with
    | zero => rfl
    | succ f ih =>
      unfold buildPoolGoFast buildPoolGo
      have hcp : ∀ hp : Bool, (match hp with | true => Nat.beq w prevW | false => false) = (hp && w == prevW) :=
        fun hp => by cases hp <;> rfl
      rw [hcp hasPrev, genCompatAcc_eq_append]
      congr 1
      cases hle : Nat.ble (Nat.add dmin 1) w
      · have hgt : ¬ (w > dmin) := by have := nat_ble_false_iff.mp hle; change w < dmin + 1 at this; omega
        simp [hgt]
      · have hgt : w > dmin := by have := Nat.ble_eq.mp hle; change dmin + 1 ≤ w at this; omega
        simp only [hgt, ite_true]
        exact ih (w - 1)
  unfold buildPoolFast buildPool
  cases hle : Nat.ble dmin wHi
  · have hge : ¬ (wHi ≥ dmin) := by have := nat_ble_false_iff.mp hle; omega
    simp [hge]
  · have hge : wHi ≥ dmin := Nat.ble_eq.mp hle
    simp only [hge, ite_true]
    exact hgo wHi (wHi - dmin + 1)

def countWt (b w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if countBitsBelow x b = w then 1 else 0) + countWt b w xs

theorem countWt_append (b w : Nat) (L1 L2 : List Nat) :
    countWt b w (L1 ++ L2) = countWt b w L1 + countWt b w L2 := by
  induction L1 with
  | nil => simp [countWt]
  | cons x xs ih => simp only [List.cons_append, countWt, ih]; omega

theorem sumPop_eq_mul_add_countWt {b dmin : Nat} {R : List Nat}
    (hbnd : ∀ x ∈ R, dmin ≤ countBitsBelow x b ∧ countBitsBelow x b ≤ dmin + 1) :
    sumPop b R = R.length * dmin + countWt b (dmin + 1) R := by
  induction R with
  | nil => simp [sumPop, countWt]
  | cons x xs ih =>
    have hx := hbnd x (List.Mem.head _)
    have ixs := ih (fun y hy => hbnd y (List.Mem.tail _ hy))
    simp only [sumPop, countWt, List.length_cons, Nat.succ_mul]
    by_cases h1 : countBitsBelow x b = dmin + 1 <;> simp [h1] <;> omega

theorem countWt_le_sub {b w : Nat} :
    ∀ (sub : List (Nat × Nat)) (R : List Nat),
      R.Nodup → (∀ x ∈ R, countBitsBelow x b = w → (w, x) ∈ sub) → countWt b w R ≤ sub.length := by
  intro sub
  induction sub with
  | nil =>
    intro R hnd hsub
    clear hnd
    induction R with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      unfold countWt
      by_cases hx : countBitsBelow x b = w
      · cases hsub x (List.Mem.head _) hx
      · simp only [hx, ite_false, Nat.zero_add]
        exact ih (fun y hy => hsub y (List.Mem.tail _ hy))
  | cons p rest ih =>
    obtain ⟨w0, m0⟩ := p
    intro R hnd hsub
    by_cases hm0 : m0 ∈ R
    · obtain ⟨R1, R2, heq, hnot1, hnot2⟩ := remove_nodup hnd hm0
      let R' := R1 ++ R2
      have hnd' : R'.Nodup := by
        rw [heq] at hnd
        have h1 := List.nodup_append.mp hnd
        have h2 := List.nodup_cons.mp h1.2.1
        exact List.nodup_append.mpr ⟨h1.1, h2.2, fun a ha b hb => h1.2.2 a ha b (List.Mem.tail _ hb)⟩
      have hsub' : ∀ x ∈ R', countBitsBelow x b = w → (w, x) ∈ rest := by
        intro x hx hwx
        have hxR : x ∈ R := by
          rw [heq]; simp only [R', List.mem_append] at hx
          rcases hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.Mem.tail _ h2)
        have hne : x ≠ m0 := by
          intro h; subst h; simp only [R', List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hnot1 h1
          · exact hnot2 h2
        cases hsub x hxR hwx with
        | head => exact absurd rfl hne
        | tail _ ht => exact ht
      have hle := ih R' hnd' hsub'
      have hcnt : countWt b w R = (if countBitsBelow m0 b = w then 1 else 0) + countWt b w R' := by
        rw [heq, countWt_append, countWt_append]; simp only [countWt]; omega
      simp only [List.length_cons]
      by_cases hmw : countBitsBelow m0 b = w <;> simp [hmw] at hcnt <;> omega
    · have hsub' : ∀ x ∈ R, countBitsBelow x b = w → (w, x) ∈ rest := by
        intro x hx hwx
        cases hsub x hx hwx with
        | head => exact absurd hx hm0
        | tail _ ht => exact ht
      have hle := ih R hnd hsub'
      simp only [List.length_cons]; omega

theorem poolRefuteHi_sound {b dmin maxT6 : Nat} (hdmin3 : 3 ≤ dmin) :
    ∀ (rem needHi usedT6 : Nat) (rows : List Nat) (subHi : List (Nat × Nat)),
      (∀ p ∈ subHi, p.1 = dmin + 1 ∧ countBitsBelow p.2 b = dmin + 1) →
      poolRefuteHi b dmin maxT6 rem needHi usedT6 rows subHi = true →
      ∀ (R : List Nat),
        R.length = rem →
        sumPop b R = rem * dmin + needHi →
        usedT6 + sumT6 b R ≤ maxT6 →
        (∀ x ∈ R, x < 2 ^ b ∧ dmin ≤ countBitsBelow x b ∧ countBitsBelow x b ≤ dmin + 1) →
        R.Pairwise (fun x y => pop2Ok (x &&& y) = true) →
        (∀ x ∈ R, allCompat x rows = true) →
        (∀ x ∈ R, countBitsBelow x b = dmin + 1 → (dmin + 1, x) ∈ subHi) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro needHi usedT6 rows subHi _ hchk R hlen hsum ht6 _ _ _ _
    cases R with
    | nil =>
      cases needHi with
      | zero =>
        unfold poolRefuteHi at hchk
        have hspec := genCompatAux_spec (rows := rows) (wOrig := dmin) (checkPrev := false) (prevM := 0)
          b b dmin 0 (Nat.le_refl b) (Nat.pow_pos (by decide))
          (fun _ _ => Nat.zero_testBit _) (by simp [countBitsBelow_zero])
        rw [genCompatAcc_eq_append, List.append_nil] at hchk
        exact poolRefute0_sound (b := b) (maxT6 := maxT6) 0 (Nat.mul 0 dmin) usedT6
          (genCompatAux rows dmin false 0 b dmin 0)
          (sortedDescW_genCompatAux (fun p hp => (hspec.1 p hp).1))
          (fun p hp => by rw [(hspec.1 p hp).1, (hspec.1 p hp).2])
          hchk [] rfl (by change 0 = 0 * dmin; omega) ht6 (by simp) List.Pairwise.nil (by simp)
      | succ _ => simp [sumPop] at hsum
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro needHi usedT6 rows subHi hsub_w hchk R hlen hsum ht6 hR_ok hpw hcompat hsubHi
    have hnd := nodup_of_pairwise_compat (fun x hx => (hR_ok x hx).1) (fun x hx => by have := (hR_ok x hx).2.1; omega) hpw
    have hcw : countWt b (dmin + 1) R = needHi := by
      have hsp := sumPop_eq_mul_add_countWt (b := b) (dmin := dmin) (fun x hx => (hR_ok x hx).2)
      rw [hlen] at hsp; omega
    cases needHi with
    | zero =>
      unfold poolRefuteHi at hchk
      rw [genCompatAcc_eq_append, List.append_nil] at hchk
      have hspec := genCompatAux_spec (rows := rows) (wOrig := dmin) (checkPrev := false) (prevM := 0)
        b b dmin 0 (Nat.le_refl b) (Nat.pow_pos (by decide))
        (fun _ _ => Nat.zero_testBit _) (by simp [countBitsBelow_zero])
      have hall_lo : ∀ x ∈ R, countBitsBelow x b = dmin := by
        intro x hx
        have hnot_hi : countBitsBelow x b ≠ dmin + 1 := by
          intro heq
          obtain ⟨R1, R2, heqR, _, _⟩ := remove_nodup hnd hx
          rw [heqR, countWt_append] at hcw; simp [countWt, heq] at hcw
        have := (hR_ok x hx).2; omega
      exact poolRefute0_sound (b := b) (maxT6 := maxT6) (rem + 1) (Nat.mul (rem + 1) dmin) usedT6
        (genCompatAux rows dmin false 0 b dmin 0)
        (sortedDescW_genCompatAux (fun p hp => (hspec.1 p hp).1))
        (fun p hp => by rw [(hspec.1 p hp).1, (hspec.1 p hp).2])
        hchk R hlen (by change sumPop b R = (rem + 1) * dmin; omega) ht6
        (fun x hx => ⟨(hR_ok x hx).1, by have := (hR_ok x hx).2.1; omega⟩)
        hpw (fun x hx => by
          rw [hall_lo x hx]
          exact hspec.2 x (hR_ok x hx).1 (fun c hc => by
            have : x.testBit c = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hR_ok x hx).1 (Nat.pow_le_pow_right (by decide) hc))
            rw [this, Nat.zero_testBit]) (hall_lo x hx) (hcompat x hx) (fun h => by contradiction))
    | succ n =>
      unfold poolRefuteHi at hchk
      have hlen_sub : hasAtLeastLen (Nat.add n 1) subHi = true := by
        rw [hasAtLeastLen_eq]
        have := countWt_le_sub subHi R hnd hsubHi
        exact Nat.ble_eq.mpr (by change n + 1 ≤ subHi.length; omega)
      rw [hlen_sub] at hchk
      clear hlen_sub
      suffices hloop : ∀ (sub' : List (Nat × Nat)),
          (∀ p ∈ sub', p.1 = dmin + 1 ∧ countBitsBelow p.2 b = dmin + 1) →
          poolLoopHi dmin maxT6 n usedT6 rows (poolRefuteHi b dmin maxT6 rem n) sub' = true →
          (∀ x ∈ R, countBitsBelow x b = dmin + 1 → (dmin + 1, x) ∈ sub') → False from
        hloop subHi hsub_w hchk hsubHi
      intro sub'
      induction sub' with
      | nil =>
        intro _ _ hsub'
        have := countWt_le_sub [] R hnd hsub'
        simp at this; omega
      | cons p rest ihsub =>
        intro hsw' hchk' hsub'
        obtain ⟨w0, m0⟩ := p
        unfold poolLoopHi at hchk'
        have hm0_w : countBitsBelow m0 b = dmin + 1 := (hsw' (w0, m0) (List.Mem.head _)).2
        have hlen_rest : hasAtLeastLen n rest = true := by
          rw [hasAtLeastLen_eq]
          have := countWt_le_sub ((w0, m0) :: rest) R hnd hsub'
          simp only [List.length_cons] at this
          exact Nat.ble_eq.mpr (by omega)
        rw [hlen_rest] at hchk'; dsimp only at hchk'
        cases hok : poolRefuteHi b dmin maxT6 rem n (Nat.add usedT6 (Nat.mul (Nat.mul (Nat.add dmin 1) (Nat.sub (Nat.add dmin 1) 1)) (Nat.sub (Nat.add dmin 1) 2))) (m0 :: rows) (filterCompat m0 rest)
        · rw [hok] at hchk'; contradiction
        · rw [hok] at hchk'
          by_cases hm0 : m0 ∈ R
          · obtain ⟨R1, R2, heq, hnot1, hnot2⟩ := remove_nodup hnd hm0
            let R' := R1 ++ R2
            have hlen' : R'.length = rem := by
              rw [heq] at hlen; simp [R', List.length_append] at hlen ⊢; omega
            have hsum' : sumPop b R' = rem * dmin + n := by
              rw [heq, sumPop_append] at hsum; simp [sumPop, hm0_w] at hsum
              rw [Nat.succ_mul] at hsum
              rw [sumPop_append]; omega
            have ht6' : Nat.add usedT6 (Nat.mul (Nat.mul (Nat.add dmin 1) (Nat.sub (Nat.add dmin 1) 1)) (Nat.sub (Nat.add dmin 1) 2)) + sumT6 b R' ≤ maxT6 := by
              rw [heq, sumT6_append] at ht6; simp [sumT6, hm0_w] at ht6
              rw [sumT6_append]
              change usedT6 + (dmin + 1) * (dmin + 1 - 1) * (dmin + 1 - 2) + (sumT6 b R1 + sumT6 b R2) ≤ maxT6
              have h1 : dmin + 1 - 1 = dmin := by omega
              have h2 : dmin + 1 - 2 = dmin - 1 := by omega
              rw [h1, h2]
              omega
            have hpw_split : R'.Pairwise (fun x y => pop2Ok (x &&& y) = true) ∧
                             (∀ y ∈ R', pop2Ok (y &&& m0) = true) := by
              rw [heq] at hpw
              exact pairwise_remove (fun x y h => by rw [Nat.and_comm]; exact h) hpw
            have hR'_in : ∀ x ∈ R', x ∈ R := by
              intro x hx; rw [heq]; simp only [R', List.mem_append] at hx
              rcases hx with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.Mem.tail _ h2)
            have hsub'' : ∀ x ∈ R', countBitsBelow x b = dmin + 1 → (dmin + 1, x) ∈ filterCompat m0 rest := by
              intro x hx hwx
              rw [mem_filterCompat]
              have hne : x ≠ m0 := by
                intro h; subst h; simp only [R', List.mem_append] at hx
                rcases hx with h1 | h2
                · exact hnot1 h1
                · exact hnot2 h2
              have hmem_rest : (dmin + 1, x) ∈ rest := by
                cases hsub' x (hR'_in x hx) hwx with
                | head => exact absurd rfl hne
                | tail _ ht => exact ht
              exact ⟨hmem_rest, hpw_split.2 x hx⟩
            exact ih n (Nat.add usedT6 (Nat.mul (Nat.mul (Nat.add dmin 1) (Nat.sub (Nat.add dmin 1) 1)) (Nat.sub (Nat.add dmin 1) 2)))
              (m0 :: rows) (filterCompat m0 rest)
              (fun q hq => hsw' q (List.Mem.tail _ (mem_filterCompat.mp hq).1))
              hok R' hlen' hsum' ht6'
              (fun x hx => hR_ok x (hR'_in x hx))
              hpw_split.1
              (fun x hx => by
                unfold allCompat
                have h1 : pop2Ok (Nat.land x m0) = true := hpw_split.2 x hx
                rw [h1]; exact hcompat x (hR'_in x hx))
              hsub''
          · have hsub'' : ∀ x ∈ R, countBitsBelow x b = dmin + 1 → (dmin + 1, x) ∈ rest := by
              intro x hx hwx
              cases hsub' x hx hwx with
              | head => exact absurd hx hm0
              | tail _ ht => exact ht
            exact ihsub (fun q hq => hsw' q (List.Mem.tail _ hq)) hchk' hsub''

/-- Master Soundness Theorem for `symRefute` (for exact weight sum `sumPop b R = remE` and column lower bound `cmin`). -/
theorem symRefute_sound {b dmin cmin maxT6 : Nat} (hdmin3 : 3 ≤ dmin) :
    ∀ (rem remE prevW prevM : Nat) (hasPrev : Bool) (usedT6 : Nat)
      (rows : List Nat) (classes : List (Nat × Nat)) (symFuel : Nat),
      Contig b classes →
      (∀ r ∈ rows, r < 2 ^ b) →
      Respects rows classes →
      (hasPrev = true → prevM ∈ rows) →
      symRefute b dmin cmin maxT6 rem remE prevW prevM hasPrev usedT6 rows classes symFuel = true →
      ∀ (R : List Nat),
        R.length = rem →
        sumPop b R = remE →
        usedT6 + sumT6 b R ≤ maxT6 →
        (∀ c < b, cmin ≤ colCount c rows + colCount c R) →
        (∀ x ∈ R, x < 2 ^ b ∧ dmin ≤ countBitsBelow x b ∧ countBitsBelow x b ≤ prevW) →
        (hasPrev = true → ∀ x ∈ R, countBitsBelow x b = prevW → canonMask x classes ≤ prevM) →
        R.Pairwise (fun x y => pop2Ok (x &&& y) = true) →
        (∀ x ∈ R, allCompat x rows = true) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro remE _ _ _ _ _ _ _ _ _ _ _ hchk R hlen hsum _ _ _ _ _ _
    cases R with
    | nil => unfold symRefute at hchk; simp [sumPop] at hsum; simp at hchk; omega
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro remE prevW prevM hasPrev usedT6 rows classes symFuel hc hrows_lt hresp hprev_mem hchk
    intro R hlen hsum ht6 hcmin hR_ok hR_prev hpw hcompat
    unfold symRefute at hchk
    have hge_min := sumPop_ge_mul (b := b) (dmin := dmin) (fun x hx => (hR_ok x hx).2.1)
    have hle_max := sumPop_le_mul (b := b) (wmax := prevW) (fun x hx => (hR_ok x hx).2.2)
    rw [hlen, hsum] at hge_min hle_max
    have hnot1 : (remE < (rem + 1) * dmin || remE > (rem + 1) * prevW) = false := by
      simp [show ¬ (remE < (rem + 1) * dmin) by omega, show ¬ (remE > (rem + 1) * prevW) by omega]
    simp only [hnot1, Bool.false_eq_true, ite_false] at hchk
    by_cases h2 : usedT6 + minT6 (rem + 1) remE > maxT6
    · have hm := minT6_le_sumT6 (b := b) (remE := remE) (by omega : remE ≤ sumPop b R)
      rw [hlen] at hm; omega
    · simp only [h2, ite_false] at hchk
      -- Every x ∈ R satisfies countBitsBelow x b ≤ remE - rem * dmin (and ≤ prevW)
      let wHi0 := remE - rem * dmin
      let wHi := if prevW < wHi0 then prevW else wHi0
      have hR_le_wHi : ∀ x ∈ R, countBitsBelow x b ≤ wHi := by
        intro x hx
        have hnd := nodup_of_pairwise_compat (fun y hy => (hR_ok y hy).1) (fun y hy => by have := (hR_ok y hy).2.1; omega) hpw
        obtain ⟨R1, R2, heq, _, _⟩ := remove_nodup hnd hx
        have hrest_ge := sumPop_ge_mul (b := b) (dmin := dmin) (L := R1 ++ R2) (fun y hy => by
          apply (hR_ok y _).2.1; rw [heq]; simp only [List.mem_append] at hy
          rcases hy with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.Mem.tail _ h2))
        have hlen_r : (R1 ++ R2).length = rem := by rw [heq] at hlen; simp [List.length_append] at hlen ⊢; omega
        have hsum_r : sumPop b R = sumPop b (R1 ++ R2) + countBitsBelow x b := by
          rw [heq, sumPop_append, sumPop_append]; simp [sumPop]; omega
        rw [hlen_r] at hrest_ge
        have hle_prev := (hR_ok x hx).2.2
        simp only [wHi, wHi0]; split <;> omega
      -- Every x ∈ R with countBitsBelow x b = prevW satisfies x < prevM (when hasPrev = true)!
      have hR_lt_prev : hasPrev = true → ∀ x ∈ R, countBitsBelow x b = prevW → x < prevM := by
        intro hp x hx hwx
        have hle_cm := le_canonMask hc (hR_ok x hx).1
        have hcm_le := hR_prev hp x hx hwx
        have hne : x ≠ prevM := by
          intro heq; subst heq
          have hok := allCompat_mem (hcompat x hx) (hprev_mem hp)
          rw [Nat.and_self] at hok
          have hle2 := countBitsBelow_of_pop2Ok (hR_ok x hx).1 hok
          have h3 := (hR_ok x hx).2.1; omega
        omega
      by_cases hsw : (classes.length == b || symFuel == 0) = true
      · -- Pool branch!
        simp only [hsw, ite_true] at hchk
        by_cases hcm0 : (cmin == 0) = true
        · simp only [hcm0, ite_true] at hchk
          by_cases hw1 : (wHi == dmin + 1) = true
          · have hwHi_eq : wHi = dmin + 1 := beq_iff_eq.mp hw1
            dsimp only [wHi, wHi0] at hw1
            simp only [hw1, ite_true] at hchk
            rw [genCompatAcc_eq_append, List.append_nil] at hchk
            have hspec := genCompatAux_spec (rows := rows) (wOrig := wHi) (checkPrev := hasPrev && wHi == prevW) (prevM := prevM)
              b b wHi 0 (Nat.le_refl b) (Nat.pow_pos (by decide))
              (fun _ _ => Nat.zero_testBit _) (by simp [countBitsBelow_zero])
            exact poolRefuteHi_sound hdmin3 (rem + 1) (remE - (rem + 1) * dmin) usedT6 rows
              (genCompatAux rows wHi (hasPrev && wHi == prevW) prevM b wHi 0)
              (fun p hp => by have := hspec.1 p hp; omega)
              hchk R hlen (by omega) ht6
              (fun x hx => ⟨(hR_ok x hx).1, (hR_ok x hx).2.1, by have := hR_le_wHi x hx; omega⟩)
              hpw hcompat
              (fun x hx hwx => by
                rw [← hwHi_eq]
                exact hspec.2 x (hR_ok x hx).1 (fun c hc => by
                  have : x.testBit c = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hR_ok x hx).1 (Nat.pow_le_pow_right (by decide) hc))
                  rw [this, Nat.zero_testBit]) (by omega) (hcompat x hx)
                  (fun hcp => by
                    rw [Bool.and_eq_true] at hcp
                    exact hR_lt_prev hcp.1 x hx (by have := beq_iff_eq.mp hcp.2; omega)))
          · dsimp only [wHi, wHi0] at hw1
            simp only [hw1] at hchk
            rw [buildPoolFast_eq] at hchk
            have ⟨hs, hsub_w, hsub_mem⟩ := buildPool_spec (b := b) (dmin := dmin) (wHi := wHi) (prevW := prevW)
              (prevM := prevM) (hasPrev := hasPrev) (rows := rows)
            exact poolRefute0_sound (rem + 1) remE usedT6 (buildPool b dmin wHi prevW prevM hasPrev rows)
              hs hsub_w hchk R hlen hsum ht6
              (fun x hx => ⟨(hR_ok x hx).1, by have := (hR_ok x hx).2.1; omega⟩)
              hpw (fun x hx => hsub_mem x (hR_ok x hx).1 (hR_ok x hx).2.1 (hR_le_wHi x hx) (hcompat x hx)
                (fun hp hwx => hR_lt_prev hp x hx hwx))
        · have hcm0f : (cmin == 0) = false := Bool.eq_false_iff.mpr hcm0
          simp only [hcm0f, Bool.false_eq_true, ite_false] at hchk
          rw [buildPoolFast_eq] at hchk
          have ⟨hs, hsub_w, hsub_mem⟩ := buildPool_spec (b := b) (dmin := dmin) (wHi := wHi) (prevW := prevW)
            (prevM := prevM) (hasPrev := hasPrev) (rows := rows)
          have ⟨hcd_len, hcd_get⟩ := colDegsGo_spec rows 0 b
          exact poolRefute_sound (rem + 1) remE usedT6 (colDegsGo rows 0 b) (buildPool b dmin wHi prevW prevM hasPrev rows)
            hcd_len hs hsub_w hchk R hlen hsum ht6
            (fun c hcb => by rw [hcd_get c hcb, Nat.zero_add]; exact hcmin c hcb)
            (fun x hx => ⟨(hR_ok x hx).1, by have := (hR_ok x hx).2.1; omega⟩)
            hpw (fun x hx => hsub_mem x (hR_ok x hx).1 (hR_ok x hx).2.1 (hR_le_wHi x hx) (hcompat x hx)
              (fun hp hwx => hR_lt_prev hp x hx hwx))
      · -- Symmetry-breaking branch!
        have hswf : (classes.length == b || symFuel == 0) = false := Bool.eq_false_iff.mpr hsw
        simp only [hswf, Bool.false_eq_true, ite_false] at hchk
        have hR_ne : R ≠ [] := by intro he; rw [he] at hlen; simp at hlen
        -- Pick r0 ∈ R maximizing (countBitsBelow r b * 2^b + canonMask r classes) -> maximizes weight w first, then canonMask!
        obtain ⟨r0, hr0_mem, hr0_max⟩ := exists_max_by (fun x => countBitsBelow x b * 2 ^ b + canonMask x classes) hR_ne
        let w := countBitsBelow r0 b
        have hw_max : ∀ x ∈ R, countBitsBelow x b ≤ w := by
          intro x hx
          have hle := hr0_max x hx
          have hcm_lt : canonMask r0 classes < 2 ^ b := canonMask_lt_two_pow hc
          apply Nat.le_of_not_lt; intro hgt
          have hge1 : countBitsBelow r0 b + 1 ≤ countBitsBelow x b := by omega
          have hmul : (countBitsBelow r0 b + 1) * 2 ^ b ≤ countBitsBelow x b * 2 ^ b := Nat.mul_le_mul_right _ hge1
          rw [Nat.succ_mul] at hmul; omega
        have hcm_max : ∀ x ∈ R, countBitsBelow x b = w → canonMask x classes ≤ canonMask r0 classes := by
          intro x hx hwx
          have hle := hr0_max x hx; dsimp only [w] at hwx; rw [hwx] at hle; omega
        have hw_ge_dmin : dmin ≤ w := (hR_ok r0 hr0_mem).2.1
        have hw_le_wHi : w ≤ wHi := hR_le_wHi r0 hr0_mem
        have hw_ge_avg : (remE + rem) / (rem + 1) ≤ w := by
          have hsum_le := sumPop_le_mul (b := b) (wmax := w) hw_max
          rw [hlen, hsum] at hsum_le
          have hstep : (remE + rem) / (rem + 1) ≤ (rem + (rem + 1) * w) / (rem + 1) :=
            Nat.div_le_div_right (by omega)
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < rem + 1), Nat.div_eq_of_lt (by omega : rem < rem + 1)] at hstep
          omega
        let wLo0 := (remE + rem) / (rem + 1)
        let wLo := if dmin > wLo0 then dmin else wLo0
        have hw_ge_wLo : wLo ≤ w := by simp only [wLo, wLo0]; split <;> omega
        have hwHi_ge_wLo : wHi ≥ wLo := by omega
        dsimp only [wHi, wHi0, wLo, wLo0] at hwHi_ge_wLo
        simp only [hwHi_ge_wLo, ite_true] at hchk
        have hokW := allDesc_sound hchk hw_ge_wLo hw_le_wHi (Nat.le_refl _)
        -- Canonicalize r0 via interval-preserving swapBits!
        obtain ⟨R', hlen', hsum', ht6', hlt', hfor', _, hpw', hcomp', hcol', hcm_mem⟩ :=
          exists_canon_perm_of_list hc hrows_lt hresp (fun x hx => (hR_ok x hx).1) r0 hr0_mem
        let m := canonMask r0 classes
        have hR'_ok : ∀ x ∈ R', x < 2 ^ b ∧ dmin ≤ countBitsBelow x b ∧ countBitsBelow x b ≤ w := by
          intro x hx
          obtain ⟨y, hy, hcy, _⟩ := hfor' x hx
          exact ⟨hlt' x hx, by rw [hcy]; exact (hR_ok y hy).2.1, by rw [hcy]; exact hw_max y hy⟩
        have hpw_R' := hpw' hpw
        have hcomp_R' := hcomp' hcompat
        have hnd' := nodup_of_pairwise_compat (fun x hx => (hR'_ok x hx).1) (fun x hx => by have := (hR'_ok x hx).2.1; omega) hpw_R'
        obtain ⟨R1, R2, heq', hnot1, hnot2⟩ := remove_nodup hnd' hcm_mem
        let Rrem := R1 ++ R2
        have hm_w : countBitsBelow m b = w := by
          have hcb_eq : ∀ (hi' : Nat) (L : List (Nat × Nat)), Contig hi' L → countBitsBelow (canonMask r0 L) hi' = countBitsBelow r0 hi' := by
            intro hi' L; induction L generalizing hi' with
            | nil => intro hL; rw [hL]; rfl
            | cons p rest ihr =>
              intro hL; obtain ⟨lo, len⟩ := p; obtain ⟨hlenp, hhi', hrest⟩ := hL
              have hbot : countBitsBelow (canonMask r0 ((lo, len) :: rest)) lo = countBitsBelow (canonMask r0 rest) lo := by
                apply countBitsBelow_congr; intro c hc'
                change (topBits lo len (countBitsIn r0 lo len) ||| canonMask r0 rest).testBit c = (canonMask r0 rest).testBit c
                rw [Nat.testBit_or, testBit_topBits (countBitsIn_le r0 lo len)]
                have hnot : ¬ (lo + len - countBitsIn r0 lo len ≤ c ∧ c < lo + len) := by have := countBitsIn_le r0 lo len; omega
                simp only [hnot, decide_false, Bool.false_or]
              have htop : countBitsIn (canonMask r0 ((lo, len) :: rest)) lo len = countBitsIn r0 lo len := by
                have hL' : Contig hi' ((lo, len) :: rest) := ⟨hlenp, hhi', hrest⟩
                have hspec := (testBit_canonMask (m := r0) hL').2 (lo, len) (List.Mem.head _)
                let k := countBitsIn r0 lo len; have hk : k ≤ len := countBitsIn_le r0 lo len
                have hgen : ∀ l ≤ len, countBitsIn (canonMask r0 ((lo, len) :: rest)) lo l = if l ≤ len - k then 0 else l - (len - k) := by
                  intro l hl; induction l with
                  | zero => simp [countBitsIn]
                  | succ l ihl =>
                    unfold countBitsIn; rw [ihl (by omega), hspec (lo + l) (by omega) (by omega)]
                    by_cases h1 : l + 1 ≤ len - k
                    · simp [h1, show ¬ (lo + len - k ≤ lo + l) by omega, show l ≤ len - k by omega, k]
                    · by_cases h2 : l ≤ len - k
                      · simp [h1, h2, show lo + len - k ≤ lo + l by omega, k]; omega
                      · simp [h1, h2, show lo + len - k ≤ lo + l by omega, k]; omega
                rw [hgen len (Nat.le_refl _)]
                by_cases h0 : len ≤ len - k
                · simp only [h0, ite_true]; omega
                · simp only [h0, ite_false]; omega
              rw [hhi', ← countBitsIn_zero_eq, ← countBitsIn_zero_eq, countBitsIn_add, countBitsIn_add,
                  Nat.zero_add, countBitsIn_zero_eq, countBitsIn_zero_eq, htop, hbot, ihr lo hrest]
          exact hcb_eq b classes hc
        have hlen_rem : Rrem.length = rem := by
          rw [heq'] at hlen'; simp [Rrem, List.length_append] at hlen' ⊢; omega
        have hsum_rem : sumPop b Rrem = remE - w := by
          dsimp only [m] at hm_w
          rw [heq', sumPop_append] at hsum'; simp [sumPop, hm_w] at hsum'
          rw [sumPop_append]; omega
        have ht6_rem : usedT6 + w * (w - 1) * (w - 2) + sumT6 b Rrem ≤ maxT6 := by
          dsimp only [m] at hm_w
          rw [heq', sumT6_append] at ht6'; simp [sumT6, hm_w] at ht6'
          rw [sumT6_append]; omega
        by_cases hcut : usedT6 + w * (w - 1) * (w - 2) + minT6 rem (remE - w) > maxT6
        · have hm := minT6_le_sumT6 (b := b) (remE := remE - w) (by omega : remE - w ≤ sumPop b Rrem)
          rw [hlen_rem] at hm; omega
        · simp only [hcut, ite_false] at hokW
          -- Show m < prevM when hasPrev = true ∧ w = prevW
          have hm_prev : hasPrev = true → w = prevW → m < prevM := by
            intro hp hwp
            have hle := hR_prev hp r0 hr0_mem hwp
            have hne : m ≠ prevM := by
              intro heq; subst heq
              have hok := allCompat_mem (hcomp_R' m hcm_mem) (hprev_mem hp)
              rw [Nat.and_self] at hok
              have hle2 := countBitsBelow_of_pop2Ok (hlt' m hcm_mem) hok
              omega
            omega
          -- Apply genCanon_complete to m!
          have hm_canon_id : ∀ c < b, m.testBit c = (canonMask m classes).testBit c := by
            intro c _
            have hid : canonMask m classes = m := by
              exact countBitsIn_canonMask_of_split hc hc (fun p hp q hq => by
                by_cases hpe : p = q
                · left; rw [hpe]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
                · exact Or.inr (contig_mem_disj hc hq hp (Ne.symm hpe)))
            rw [hid]
          obtain ⟨ncls, hncls_mem, hncls_c, hncls_resp, hncls_ref⟩ :=
            genCanon_complete (hlt' m hcm_mem) (hcomp_R' m hcm_mem) hm_prev b classes w 0
              (Nat.le_refl b) hc hresp (Nat.pow_pos (by decide)) (fun _ h1 h2 => by omega)
              (fun _ _ => Nat.zero_testBit _) hm_w.symm hm_canon_id
          have hrec_ok := allList_sound hokW hncls_mem
          have hpw_split : Rrem.Pairwise (fun x y => pop2Ok (x &&& y) = true) ∧
                           (∀ y ∈ Rrem, pop2Ok (y &&& m) = true) := by
            rw [heq'] at hpw_R'
            exact pairwise_remove (fun x y h => by rw [Nat.and_comm]; exact h) hpw_R'
          have hRrem_in_R' : ∀ x ∈ Rrem, x ∈ R' := by
            intro x hx; rw [heq']; simp only [Rrem, List.mem_append] at hx
            rcases hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.Mem.tail _ h2)
          have hcmin_rem : ∀ c < b, cmin ≤ colCount c (m :: rows) + colCount c Rrem := by
            intro c hcb
            have h1 := hcol' cmin hcmin c hcb
            have hcc : colCount c R' = (if m.testBit c then 1 else 0) + colCount c Rrem := by
              rw [heq', colCount_append, colCount_append]; simp only [colCount]; dsimp only [m]; omega
            simp only [colCount]; omega
          exact ih (remE - w) w m true (usedT6 + w * (w - 1) * (w - 2)) (m :: rows) ncls (symFuel - 1)
            hncls_c
            (fun r hr => by cases hr with | head => exact hlt' m hcm_mem | tail _ hr' => exact hrows_lt r hr')
            hncls_resp
            (fun _ => List.Mem.head _)
            hrec_ok Rrem hlen_rem hsum_rem ht6_rem hcmin_rem
            (fun x hx => hR'_ok x (hRrem_in_R' x hx))
            (fun _ x hx hwx => by
              have hle_ref := canonMask_refine_le (x := x) hc hncls_c hncls_ref
              obtain ⟨y, hy, hcy, hcmy⟩ := hfor' x (hRrem_in_R' x hx)
              have hle_m := hcm_max y hy (by omega)
              omega)
            hpw_split.1
            (fun x hx => by
              unfold allCompat
              have h1 : pop2Ok (Nat.land x m) = true := hpw_split.2 x hx
              rw [h1]; exact hcomp_R' x (hRrem_in_R' x hx))

/-! ## Section 6: Bridge from `BinMatrix a b` to `Z23UB a b U` -/

/-- Flipping one `1`-entry to `0` preserves `IsK23Free` and reduces `countOnes` by `1`. -/
theorem exists_k23Free_countOnes_eq {a b k : Nat} {A : BinMatrix a b}
    (hf : IsK23Free A) (hge : k ≤ countOnes A) :
    ∃ B : BinMatrix a b, IsK23Free B ∧ countOnes B = k := by
  suffices hstep : ∀ (d : Nat) (A : BinMatrix a b), IsK23Free A → countOnes A = k + d →
      ∃ B : BinMatrix a b, IsK23Free B ∧ countOnes B = k by
    exact hstep (countOnes A - k) A hf (by omega)
  intro d; induction d with
  | zero => intro A hf heq; exact ⟨A, hf, heq⟩
  | succ d ih =>
    intro A hf heq
    -- Find some (r0, c0) with A r0 c0 = true
    have hpos : 1 ≤ sumFin (fun r : Fin a => rdeg A r) := by rw [← countOnes_eq_sum_rdeg]; omega
    have hex_r : ∃ r0 : Fin a, 1 ≤ rdeg A r0 := by
      apply Classical.byContradiction; intro hno
      have h0 : sumFin (fun r : Fin a => rdeg A r) = 0 := by
        calc sumFin (fun r : Fin a => rdeg A r)
            = sumFin (fun _ : Fin a => 0) := sumFin_congr (fun r => Classical.byContradiction (fun hne => hno ⟨r, by omega⟩))
          _ = 0 := sumFin_zero
      omega
    obtain ⟨r0, hr0⟩ := hex_r
    obtain ⟨c0, hc0⟩ := exists_one_true (p := fun c => A r0 c) hr0
    let A' : BinMatrix a b := fun r c => if r.val = r0.val ∧ c.val = c0.val then false else A r c
    have hA'free : IsK23Free A' := by
      intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
      have himp : ∀ r c, A' r c = true → A r c = true := by
        intro r c h; simp only [A'] at h
        split at h
        · contradiction
        · exact h
      exact hf ⟨r1, r2, c1, c2, c3, hr, hc12, hc23,
        himp _ _ h11, himp _ _ h12, himp _ _ h13, himp _ _ h21, himp _ _ h22, himp _ _ h23⟩
    have hA'cnt : countOnes A' + 1 = countOnes A := by
      rw [countOnes_eq_sum_rdeg, countOnes_eq_sum_rdeg]
      have s1 := sumFin_split (rdeg A') r0
      have s2 := sumFin_split (rdeg A) r0
      have hother : sumFin (fun r : Fin a => if decide (r.val ≠ r0.val) then rdeg A' r else 0) =
                    sumFin (fun r : Fin a => if decide (r.val ≠ r0.val) then rdeg A r else 0) := by
        apply sumFin_congr; intro r
        by_cases hne : r.val ≠ r0.val
        · have hd : decide (r.val ≠ r0.val) = true := decide_eq_true hne
          simp only [hd, ite_true]
          unfold rdeg; apply sumFin_congr; intro c; simp [A', hne]
        · simp [hne]
      have hr0_eq : rdeg A' r0 + 1 = rdeg A r0 := by
        have t1 := sumFin_split (fun c : Fin b => if A' r0 c then 1 else 0) c0
        have t2 := sumFin_split (fun c : Fin b => if A r0 c then 1 else 0) c0
        have hoc : sumFin (fun c : Fin b => if decide (c.val ≠ c0.val) then (if A' r0 c then 1 else 0) else 0) =
                   sumFin (fun c : Fin b => if decide (c.val ≠ c0.val) then (if A r0 c then 1 else 0) else 0) := by
          apply sumFin_congr; intro c
          by_cases hne : c.val ≠ c0.val
          · simp [A', hne]
          · simp [hne]
        have hf0 : A' r0 c0 = false := by simp [A']
        rw [hf0, hoc] at t1; rw [hc0] at t2
        change sumFin (fun c : Fin b => if A' r0 c then 1 else 0) + 1 = sumFin (fun c : Fin b => if A r0 c then 1 else 0)
        simp at t1 t2; omega
      omega
    exact ih A' hA'free (by omega)

/-- Convert a Boolean row `f : Fin b → Bool` to its `Nat` bitmask `< 2^b`. -/
def maskOfRow : {b : Nat} → (Fin b → Bool) → Nat
  | 0, _ => 0
  | b + 1, f => maskOfRow (fun c : Fin b => f c.castSucc) + (if f (Fin.last b) then 2 ^ b else 0)

theorem maskOfRow_lt {b : Nat} (f : Fin b → Bool) : maskOfRow f < 2 ^ b := by
  induction b with
  | zero => simp [maskOfRow]
  | succ b ih =>
    unfold maskOfRow
    have h1 := ih (fun c => f c.castSucc)
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
    cases f (Fin.last b) <;> simp <;> omega

theorem testBit_maskOfRow {b : Nat} (f : Fin b → Bool) (c : Fin b) :
    (maskOfRow f).testBit c.val = f c := by
  induction b with
  | zero => exact Fin.elim0 c
  | succ b ih =>
    unfold maskOfRow
    have hlt := maskOfRow_lt (fun i : Fin b => f i.castSucc)
    by_cases hlast : c.val = b
    · have hceq : c = Fin.last b := Fin.ext hlast
      rw [hceq]; simp only [Fin.val_last]
      cases hfb : f (Fin.last b)
      · simp [Nat.testBit_lt_two_pow hlt]
      · simp only [ite_true]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (maskOfRow (fun i : Fin b => f i.castSucc) + 2 ^ b) / 2 ^ b = 1 := by
          have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
          rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hlt]
        rw [hdiv]; rfl
    · have hclt : c.val < b := by omega
      have hceq : c = (⟨c.val, hclt⟩ : Fin b).castSucc := Fin.ext rfl
      rw [hceq]; simp only [Fin.val_castSucc]
      cases hfb : f (Fin.last b)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih (fun i => f i.castSucc) ⟨c.val, hclt⟩
      · simp only [ite_true]
        have hadd_or : maskOfRow (fun i : Fin b => f i.castSucc) + 2 ^ b =
                       maskOfRow (fun i : Fin b => f i.castSucc) ||| (1 <<< b) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          -- Since maskOfRow < 2^b, adding 2^b equals bitwise OR with 2^b!
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hkb : k < b
          · have hne : b ≠ k := by omega
            simp only [hne, decide_false, Bool.or_false]
            have hpow_div : 2 ^ b = 2 ^ (b - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
            have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
            have hmod2 : 2 ^ (b - k) % 2 = 0 := by
              have hge1 : 1 ≤ b - k := by omega
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge1
              rw [ht, Nat.add_comm, Nat.pow_succ]; omega
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                hpow_div, Nat.add_mul_div_right _ _ hpos, Nat.and_comm 1, Nat.and_comm 1,
                Nat.and_one_is_mod, Nat.and_one_is_mod]
            have : (maskOfRow (fun i : Fin b => f i.castSucc) / 2 ^ k + 2 ^ (b - k)) % 2 =
                   (maskOfRow (fun i : Fin b => f i.castSucc) / 2 ^ k) % 2 := by omega
            rw [this]
          · by_cases heq : k = b
            · subst heq
              simp only [decide_true, Bool.or_true]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
              rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hlt]; rfl
            · have hne : b ≠ k := by omega
              have hlt1 : maskOfRow (fun i : Fin b => f i.castSucc) < 2 ^ k :=
                Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
              have hlt2 : maskOfRow (fun i : Fin b => f i.castSucc) + 2 ^ b < 2 ^ k := by
                have h2b : 2 ^ b + 2 ^ b ≤ 2 ^ k := by
                  have : 2 ^ (b + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
                  rw [Nat.pow_succ] at this; omega
                omega
              rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
              simp [hne]
        rw [hadd_or, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have hne : b ≠ c.val := by omega
        simp only [hne, decide_false, Bool.or_false]
        exact ih (fun i => f i.castSucc) ⟨c.val, hclt⟩

def rowMaskList {a b : Nat} (A : BinMatrix a b) : (k : Nat) → (k ≤ a) → List Nat
  | 0, _ => []
  | k + 1, hk => maskOfRow (A ⟨k, hk⟩) :: rowMaskList A k (by omega)

theorem cdeg_ge_of_del_col_k23 {a b U_del E : Nat} {A : BinMatrix a b}
    (hf : IsK23Free A) (hdel : Z23UB a (b - 1) U_del) (hge : E ≤ countOnes A) (c0 : Fin b) :
    E ≤ U_del + cdeg A c0 := by
  let pr := fun _ : Fin a => true
  let pc := fun c : Fin b => decide (c.val ≠ c0.val)
  have hcp_r : countP pr = a := countP_true _
  have hcp_c : countP pc = b - 1 := countP_ne c0
  let B : BinMatrix a (b - 1) :=
    fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK23Free B := by
    have hsub := isK23Free_submatrix hf pr pc
    intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  have hBcnt : countOnes B = countOnes A - cdeg A c0 := by
    have heq : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {p q : Nat} (heq : p = q) (f1 : Fin p → Nat) (f2 : Fin q → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro p q heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [heq, countOnes_submatrix]
    have hsp := countOnes_split_col A c0
    have hsum : sumFin (fun r : Fin a => if pr r then sumFin (fun c : Fin b => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                countOnes (submatrix A (fun r => A r c0) pc) + countOnes (submatrix A (fun r => !(A r c0)) pc) := by
      rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
      apply sumFin_congr; intro r; cases A r c0 <;> simp [pr]
    dsimp only [pr, pc] at hsum; rw [hsum]; omega
  have hBub := hdel B hBfree
  omega

/-- Row-degree upper bound from uniform column-degree lower bound `cmin`:
In any `K_{2,3}`-free `a × b` matrix with every column degree `≥ cmin`,
every row `r0` satisfies `cmin * rdeg A r0 ≤ rdeg A r0 + 2 * (a - 1)`. -/
theorem rdeg_mul_cmin_le {a b cmin : Nat} {A : BinMatrix a b}
    (hf : IsK23Free A) (hcmin : ∀ c : Fin b, cmin ≤ cdeg A c) (r0 : Fin a) :
    cmin * rdeg A r0 ≤ rdeg A r0 + 2 * (a - 1) := by
  have h1 : cmin * rdeg A r0 ≤ sumFin (fun c : Fin b => if A r0 c then cdeg A c else 0) := by
    unfold rdeg
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin; intro c
    cases A r0 c <;> simp [hcmin c]
  have h2 : sumFin (fun c : Fin b => if A r0 c then cdeg A c else 0) =
            sumFin (fun r : Fin a => sumFin (fun c : Fin b => if A r0 c && A r c then 1 else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro c
    cases hrc : A r0 c
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact sumFin_zero.symm
    · simp only [ite_true, Bool.true_and]; rfl
  have h3 : sumFin (fun r : Fin a => sumFin (fun c : Fin b => if A r0 c && A r c then 1 else 0)) =
            rdeg A r0 + sumFin (fun r : Fin a => if r.val ≠ r0.val then commonCols A r0 r else 0) := by
    have hsplit : sumFin (fun r : Fin a => sumFin (fun c : Fin b => if A r0 c && A r c then 1 else 0)) =
                  sumFin (fun r : Fin a => if r.val = r0.val then rdeg A r0 else 0) +
                  sumFin (fun r : Fin a => if r.val ≠ r0.val then commonCols A r0 r else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro r
      by_cases heq : r.val = r0.val
      · have hreq : r = r0 := Fin.ext heq
        subst hreq
        simp only [ite_true, ne_eq, not_true_eq_false, ite_false, Nat.add_zero]
        unfold rdeg; apply sumFin_congr; intro c; cases A r c <;> simp
      · simp only [heq, ite_false, ne_eq, not_false_eq_true, ite_true, Nat.zero_add]
        rfl
    have hself : sumFin (fun r : Fin a => if r.val = r0.val then rdeg A r0 else 0) = rdeg A r0 := by
      have hgen : ∀ (k : Nat) (x : Nat), x < k →
          sumFin (fun i : Fin k => if i.val = x then rdeg A r0 else 0) = rdeg A r0 := by
        intro k; induction k with
        | zero => intro _ hx; omega
        | succ k ih =>
          intro x hx; unfold sumFin; simp only [Fin.val_castSucc, Fin.val_last]
          by_cases hxk : x = k
          · subst hxk
            have hz : sumFin (fun i : Fin x => if i.val = x then rdeg A r0 else 0) = 0 := by
              rw [sumFin_congr (g := fun _ : Fin x => 0) (fun i => by simp [Nat.ne_of_lt i.isLt])]
              exact sumFin_zero
            rw [hz]; simp
          · have hne : ¬ (k = x) := by omega
            simp only [hne, ite_false, Nat.add_zero]
            exact ih x (by omega)
      exact hgen a r0.val r0.isLt
    rw [hsplit, hself]
  have h4 : sumFin (fun r : Fin a => if r.val ≠ r0.val then commonCols A r0 r else 0) ≤ 2 * (a - 1) := by
    have hle : sumFin (fun r : Fin a => if r.val ≠ r0.val then commonCols A r0 r else 0) ≤
               sumFin (fun r : Fin a => if r.val ≠ r0.val then 2 else 0) := by
      apply sumFin_le_sumFin; intro r
      by_cases hne : r.val ≠ r0.val
      · simp only [hne, ne_eq, not_false_eq_true, ite_true]
        have := commonCols_le_two hf (r1 := r0) (r2 := r) (by omega)
        exact this
      · simp [hne]
    have hcnt : sumFin (fun r : Fin a => if r.val ≠ r0.val then 2 else 0) = 2 * countP (fun r : Fin a => decide (r.val ≠ r0.val)) := by
      unfold countP; rw [← sumFin_mul_left]
      apply sumFin_congr; intro r; by_cases hne : r.val ≠ r0.val <;> simp [hne]
    rw [hcnt, countP_ne r0] at hle
    exact hle
  omega

/-- Master Theorem: Any `Z23UB a b U` proved by `checkZ23 a b (U + 1) dmin cmin wMax symSteps = true`
(for arbitrary width `b`, given `3 ≤ dmin`, row-deletion bound `Z23UB (a - 1) b (U + 1 - dmin)`,
column-deletion bound `Z23UB a (b - 1) (U + 1 - cmin)`, and valid row-degree ceiling `wMax`) is kernel-sound! -/
theorem z23UB_of_checkZ23 {a b U dmin cmin wMax symSteps : Nat}
    (hdmin3 : 3 ≤ dmin) (hdm_le : dmin ≤ U + 1) (hcm_le : cmin ≤ U + 1)
    (hwmax : b ≤ wMax ∨ 2 * (a - 1) < (cmin - 1) * (wMax + 1))
    (hdel : Z23UB (a - 1) b (U + 1 - dmin))
    (hdel_col : cmin = 0 ∨ Z23UB a (b - 1) (U + 1 - cmin))
    (hchk : checkZ23 a b (U + 1) dmin cmin wMax symSteps = true) :
    Z23UB a b U := by
  intro A0 hf0
  apply Nat.le_of_not_lt; intro hgt
  obtain ⟨A, hf, hcnt⟩ := exists_k23Free_countOnes_eq hf0 (by omega : U + 1 ≤ countOnes A0)
  unfold checkZ23 at hchk
  by_cases hb0 : b = 0
  · subst hb0
    have hz : countOnes A = 0 := by unfold countOnes; simp [sumFin, sumFin_zero]
    omega
  · have hb0f : (b == 0) = false := beq_false_of_ne hb0
    simp only [hb0f, Bool.false_eq_true, ite_false] at hchk
    have hrmin : ∀ r : Fin a, dmin ≤ rdeg A r := by
      intro r; have := rdeg_ge_of_del_row_k23 hf hdel (by omega : U + 1 ≤ countOnes A) r; omega
    have hcmin : ∀ c : Fin b, cmin ≤ cdeg A c := by
      intro c
      rcases hdel_col with hz | hdc
      · omega
      · have := cdeg_ge_of_del_col_k23 hf hdc (by omega : U + 1 ≤ countOnes A) c; omega
    have hrmax : ∀ r : Fin a, rdeg A r ≤ wMax := by
      intro r
      rcases hwmax with hle | hlt
      · exact Nat.le_trans (rdeg_le A r) hle
      · have hmul := rdeg_mul_cmin_le hf hcmin r
        apply Nat.le_of_not_lt; intro hrgt
        have h1 : (cmin - 1) * (wMax + 1) ≤ (cmin - 1) * rdeg A r := Nat.mul_le_mul_left _ hrgt
        have h2 : (cmin - 1) * rdeg A r + rdeg A r = cmin * rdeg A r := by
          cases cmin with
          | zero => simp at hlt
          | succ cm => rw [Nat.succ_sub_one, Nat.succ_mul]
        omega
    let R := rowMaskList A a (Nat.le_refl a)
    have hprops : ∀ (k : Nat) (hk : k ≤ a),
        (rowMaskList A k hk).length = k ∧
        sumPop b (rowMaskList A k hk) = sumFin (fun r : Fin k => rdeg A ⟨r.val, by omega⟩) ∧
        sumT6 b (rowMaskList A k hk) = sumFin (fun r : Fin k => rdeg A ⟨r.val, by omega⟩ * (rdeg A ⟨r.val, by omega⟩ - 1) * (rdeg A ⟨r.val, by omega⟩ - 2)) ∧
        (∀ c : Fin b, colCount c.val (rowMaskList A k hk) = sumFin (fun r : Fin k => if A ⟨r.val, by omega⟩ c then 1 else 0)) ∧
        (∀ x ∈ rowMaskList A k hk, x < 2 ^ b ∧ dmin ≤ countBitsBelow x b ∧ countBitsBelow x b ≤ wMax) ∧
        (rowMaskList A k hk).Pairwise (fun x y => pop2Ok (x &&& y) = true) := by
      intro k; induction k with
      | zero => intro _; exact ⟨rfl, rfl, rfl, fun _ => rfl, by simp [rowMaskList], List.Pairwise.nil⟩
      | succ k ihk =>
        intro hk
        have ⟨hlen, hsum, ht6, hcol, hok, hpw⟩ := ihk (by omega)
        have hpop_eq : countBitsBelow (maskOfRow (A ⟨k, hk⟩)) b = rdeg A ⟨k, hk⟩ := by
          rw [← sumFin_testBit_eq_countBitsBelow]
          unfold rdeg; apply sumFin_congr; intro c; rw [testBit_maskOfRow]
        refine ⟨by simp [rowMaskList, hlen], ?_, ?_, ?_, ?_, ?_⟩
        · change countBitsBelow (maskOfRow (A ⟨k, hk⟩)) b + sumPop b (rowMaskList A k (by omega)) =
                 sumFin (fun r : Fin k => rdeg A ⟨r.val, by omega⟩) + rdeg A ⟨k, hk⟩
          rw [hpop_eq, hsum]; omega
        · change countBitsBelow (maskOfRow (A ⟨k, hk⟩)) b * (countBitsBelow (maskOfRow (A ⟨k, hk⟩)) b - 1) * (countBitsBelow (maskOfRow (A ⟨k, hk⟩)) b - 2) +
                 sumT6 b (rowMaskList A k (by omega)) =
                 sumFin (fun r : Fin k => rdeg A ⟨r.val, by omega⟩ * (rdeg A ⟨r.val, by omega⟩ - 1) * (rdeg A ⟨r.val, by omega⟩ - 2)) +
                 rdeg A ⟨k, hk⟩ * (rdeg A ⟨k, hk⟩ - 1) * (rdeg A ⟨k, hk⟩ - 2)
          rw [hpop_eq, ht6]; omega
        · intro c
          change (if (maskOfRow (A ⟨k, hk⟩)).testBit c.val then 1 else 0) + colCount c.val (rowMaskList A k (by omega)) =
                 sumFin (fun r : Fin k => if A ⟨r.val, by omega⟩ c then 1 else 0) + (if A ⟨k, hk⟩ c then 1 else 0)
          rw [testBit_maskOfRow, hcol c]; omega
        · intro x hx; unfold rowMaskList at hx
          cases hx with
          | head =>
            exact ⟨maskOfRow_lt _, by rw [hpop_eq]; exact hrmin ⟨k, hk⟩, by rw [hpop_eq]; exact hrmax ⟨k, hk⟩⟩
          | tail _ hm => exact hok x hm
        · unfold rowMaskList; refine List.pairwise_cons.mpr ⟨?_, hpw⟩
          intro y hy
          have hex_j : ∀ (m : Nat) (hm : m ≤ a), y ∈ rowMaskList A m hm → ∃ j : Fin a, j.val < m ∧ y = maskOfRow (A j) := by
            intro m; induction m with
            | zero => intro _ hmem; cases hmem
            | succ m' ihm' =>
              intro hm hmem; unfold rowMaskList at hmem
              cases hmem with
              | head => exact ⟨⟨m', hm⟩, Nat.lt_succ_self m', rfl⟩
              | tail _ ht =>
                obtain ⟨j, hj, hy'⟩ := ihm' (by omega) ht
                exact ⟨j, by omega, hy'⟩
          obtain ⟨j, hj, rfl⟩ := hex_j k (by omega) hy
          have hcomm := commonCols_le_two hf (r1 := ⟨k, hk⟩) (r2 := j) (by dsimp; omega)
          have hand_eq : countBitsBelow (maskOfRow (A ⟨k, hk⟩) &&& maskOfRow (A j)) b = commonCols A ⟨k, hk⟩ j := by
            rw [← sumFin_testBit_eq_countBitsBelow]
            unfold commonCols countP; apply sumFin_congr; intro c
            rw [Nat.testBit_and, testBit_maskOfRow, testBit_maskOfRow]
          exact pop2Ok_of_countBitsBelow (land_lt_two_pow (maskOfRow_lt _)) (by omega)
    have ⟨hlen, hsum, ht6, hcol, hok, hpw⟩ := hprops a (Nat.le_refl a)
    have hsum_eq : sumPop b R = U + 1 := by
      rw [hsum]; change sumFin (fun r : Fin a => rdeg A r) = U + 1
      rw [← countOnes_eq_sum_rdeg, hcnt]
    have ht6_le : 0 + sumT6 b R ≤ b * (b - 1) * (b - 2) := by
      rw [Nat.zero_add, ht6]
      exact kst_k23_rows hf
    have hcmin_R : ∀ c < b, cmin ≤ colCount c [] + colCount c R := by
      intro c hcb
      change cmin ≤ 0 + colCount c R
      rw [Nat.zero_add, hcol ⟨c, hcb⟩]
      exact hcmin ⟨c, hcb⟩
    have hc_init : Contig b [(0, b)] := ⟨by omega, by omega, rfl⟩
    exact symRefute_sound hdmin3 a (U + 1) wMax 0 false 0 [] [(0, b)] symSteps
      hc_init (by simp) (by intro _ hr; cases hr) (by intro h; contradiction) hchk
      R hlen hsum_eq ht6_le hcmin_R hok (by intro h; contradiction) hpw (fun _ _ => rfl)

end Zarankiewicz.Z23Cert


import ZarankiewiczCore

/-!
# Zarankiewicz Extremal Graph Theory — Pure Lean 4 Kernel-Verified Upper Bounds

Zero external dependencies (pure Lean 4 `Init` only — no Mathlib, no `native_decide`, no `sorry`).
Proves general extremal graph theory upper-bound theorems for `K_{2,2}`, `K_{2,3}`, and `K_{3,3}`:
1. Exact submatrix extraction (`embedP`) with strict monotonicity and sum preservation
2. Kővári–Sós–Turán double counting (`choose2`, `choose3`) + integer Jensen convexity
3. Minimum-degree row/column deletion bounds
4. Culik–Guy–Roman neighborhood split bounds (`K_{3,3} → K_{2,3} → K_{2,2}`)
5. Roman's double-sum inequality with affine supporting-line certificates
-/

namespace Zarankiewicz

/-! ## Forbidden Subgraphs `K_{2,2}` and `K_{2,3}` & Upper Bound Definitions -/

def HasK22 {m n : Nat} (A : BinMatrix m n) : Prop :=
  ∃ (r1 r2 : Fin m) (c1 c2 : Fin n),
    r1.val < r2.val ∧ c1.val < c2.val ∧
    A r1 c1 = true ∧ A r1 c2 = true ∧
    A r2 c1 = true ∧ A r2 c2 = true

def IsK22Free {m n : Nat} (A : BinMatrix m n) : Prop := ¬ HasK22 A

def HasK23 {m n : Nat} (A : BinMatrix m n) : Prop :=
  ∃ (r1 r2 : Fin m) (c1 c2 c3 : Fin n),
    r1.val < r2.val ∧ c1.val < c2.val ∧ c2.val < c3.val ∧
    A r1 c1 = true ∧ A r1 c2 = true ∧ A r1 c3 = true ∧
    A r2 c1 = true ∧ A r2 c2 = true ∧ A r2 c3 = true

def IsK23Free {m n : Nat} (A : BinMatrix m n) : Prop := ¬ HasK23 A

def Z22UB (m n U : Nat) : Prop := ∀ A : BinMatrix m n, IsK22Free A → countOnes A ≤ U
def Z23UB (m n U : Nat) : Prop := ∀ A : BinMatrix m n, IsK23Free A → countOnes A ≤ U
def ZarankiewiczUpperBound (m n U : Nat) : Prop := ∀ A : BinMatrix m n, IsK33Free A → countOnes A ≤ U

/-- Exact determination `Z(m, n, 3, 3) = k`. -/
def ZarankiewiczExact (m n k : Nat) : Prop :=
  ZarankiewiczLowerBound m n k ∧ ZarankiewiczUpperBound m n k

/-! ## Basic `sumFin` Lemmas -/

theorem sumFin_le_sumFin {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold sumFin
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem sumFin_const (k c : Nat) : sumFin (fun _ : Fin k => c) = k * c := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin
    simp only
    rw [ih, Nat.succ_mul]

theorem sumFin_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin
    simp only
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem sumFin_le_const {k : Nat} {f : Fin k → Nat} {c : Nat} (h : ∀ i, f i ≤ c) :
    sumFin f ≤ k * c := by
  calc sumFin f ≤ sumFin (fun _ : Fin k => c) := sumFin_le_sumFin h
    _ = k * c := sumFin_const k c

theorem sumFin_ge_const {k : Nat} {f : Fin k → Nat} {c : Nat} (h : ∀ i, c ≤ f i) :
    k * c ≤ sumFin f := by
  calc k * c = sumFin (fun _ : Fin k => c) := (sumFin_const k c).symm
    _ ≤ sumFin f := sumFin_le_sumFin h

theorem exists_le_avg {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ i : Fin k, k * f i ≤ sumFin f := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨Fin.last 0, ?_⟩
      simp [sumFin]
    | succ k' =>
      obtain ⟨j, hj⟩ := ih (by omega) (fun i => f i.castSucc)
      by_cases hle : f (Fin.last (k' + 1)) ≤ f j.castSucc
      · refine ⟨Fin.last (k' + 1), ?_⟩
        unfold sumFin
        have h1 : (k' + 1) * f (Fin.last (k' + 1)) ≤ (k' + 1) * f j.castSucc :=
          Nat.mul_le_mul_left _ hle
        rw [Nat.succ_mul]
        omega
      · refine ⟨j.castSucc, ?_⟩
        unfold sumFin
        rw [Nat.succ_mul]
        omega

theorem exists_ge_avg {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ i : Fin k, sumFin f ≤ k * f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨Fin.last 0, ?_⟩
      simp [sumFin]
    | succ k' =>
      obtain ⟨j, hj⟩ := ih (by omega) (fun i => f i.castSucc)
      by_cases hle : f j.castSucc ≤ f (Fin.last (k' + 1))
      · refine ⟨Fin.last (k' + 1), ?_⟩
        unfold sumFin
        have h1 : (k' + 1) * f j.castSucc ≤ (k' + 1) * f (Fin.last (k' + 1)) :=
          Nat.mul_le_mul_left _ hle
        rw [Nat.succ_mul]
        omega
      · refine ⟨j.castSucc, ?_⟩
        unfold sumFin
        rw [Nat.succ_mul]
        omega

/-! ## Row & Column Degrees -/

def rdeg {m n : Nat} (A : BinMatrix m n) (r : Fin m) : Nat :=
  sumFin (fun c : Fin n => if A r c then 1 else 0)

def cdeg {m n : Nat} (A : BinMatrix m n) (c : Fin n) : Nat :=
  sumFin (fun r : Fin m => if A r c then 1 else 0)

theorem countOnes_eq_sum_rdeg {m n : Nat} (A : BinMatrix m n) :
    countOnes A = sumFin (rdeg A) := rfl

theorem countOnes_eq_sum_cdeg {m n : Nat} (A : BinMatrix m n) :
    countOnes A = sumFin (cdeg A) :=
  sumFin_comm (fun r c => if A r c then 1 else 0)

theorem rdeg_le {m n : Nat} (A : BinMatrix m n) (r : Fin m) : rdeg A r ≤ n := by
  unfold rdeg
  calc sumFin (fun c : Fin n => if A r c then 1 else 0) ≤ n * 1 :=
        sumFin_le_const (fun c => by cases A r c <;> simp)
    _ = n := Nat.mul_one n

theorem cdeg_le {m n : Nat} (A : BinMatrix m n) (c : Fin n) : cdeg A c ≤ m := by
  unfold cdeg
  calc sumFin (fun r : Fin m => if A r c then 1 else 0) ≤ m * 1 :=
        sumFin_le_const (fun r => by cases A r c <;> simp)
    _ = m := Nat.mul_one m

theorem countOnes_le_mul {m n : Nat} (A : BinMatrix m n) : countOnes A ≤ m * n := by
  rw [countOnes_eq_sum_rdeg]
  exact sumFin_le_const (rdeg_le A)

/-! ## Base Cases & Symmetry -/

theorem z22UB_base {m n : Nat} : Z22UB m n (m * n) := fun A _ => countOnes_le_mul A
theorem z23UB_base {m n : Nat} : Z23UB m n (m * n) := fun A _ => countOnes_le_mul A
theorem z33UB_base {m n : Nat} : ZarankiewiczUpperBound m n (m * n) := fun A _ => countOnes_le_mul A

theorem z22UB_symm {m n U : Nat} (h : Z22UB m n U) : Z22UB n m U := by
  intro A hfree
  let AT : BinMatrix m n := fun r c => A c r
  have hcnt : countOnes AT = countOnes A :=
    (sumFin_comm (fun c r => if A c r then 1 else 0)).symm
  rw [← hcnt]
  apply h AT
  intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
  exact hfree ⟨c1, c2, r1, r2, hc, hr, h11, h21, h12, h22⟩

theorem z33UB_symm {m n U : Nat} (h : ZarankiewiczUpperBound m n U) :
    ZarankiewiczUpperBound n m U := by
  intro A hfree
  let AT : BinMatrix m n := fun r c => A c r
  have hcnt : countOnes AT = countOnes A :=
    (sumFin_comm (fun c r => if A c r then 1 else 0)).symm
  rw [← hcnt]
  apply h AT
  intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
         h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  exact hfree ⟨c1, c2, c3, r1, r2, r3, hc12, hc23, hr12, hr23,
               h11, h21, h31, h12, h22, h32, h13, h23, h33⟩

theorem z22UB_mono {m n U U' : Nat} (h : Z22UB m n U) (hle : U ≤ U') : Z22UB m n U' :=
  fun A hf => Nat.le_trans (h A hf) hle

theorem z23UB_mono {m n U U' : Nat} (h : Z23UB m n U) (hle : U ≤ U') : Z23UB m n U' :=
  fun A hf => Nat.le_trans (h A hf) hle

theorem z33UB_mono {m n U U' : Nat} (h : ZarankiewiczUpperBound m n U) (hle : U ≤ U') :
    ZarankiewiczUpperBound m n U' :=
  fun A hf => Nat.le_trans (h A hf) hle

/-! ## Order-Preserving Submatrix Embedding (`embedP`) -/

def countP {n : Nat} (p : Fin n → Bool) : Nat :=
  sumFin (fun i => if p i then 1 else 0)

theorem countP_complement {n : Nat} (p : Fin n → Bool) :
    countP p + countP (fun i => !(p i)) = n := by
  unfold countP
  rw [← sumFin_add]
  have h : ∀ i : Fin n, (if p i then 1 else 0) + (if !(p i) then 1 else 0) = 1 := by
    intro i; cases p i <;> rfl
  rw [sumFin_congr h, sumFin_const, Nat.mul_one]

theorem countP_succ_true {n : Nat} (p : Fin (n + 1) → Bool) (h : p (Fin.last n) = true) :
    countP p = countP (fun j : Fin n => p j.castSucc) + 1 := by
  change sumFin (fun j : Fin n => if p j.castSucc then 1 else 0) + (if p (Fin.last n) then 1 else 0) = _
  rw [h]; rfl

theorem countP_succ_false {n : Nat} (p : Fin (n + 1) → Bool) (h : p (Fin.last n) = false) :
    countP p = countP (fun j : Fin n => p j.castSucc) := by
  change sumFin (fun j : Fin n => if p j.castSucc then 1 else 0) + (if p (Fin.last n) then 1 else 0) = _
  rw [h]; simp [countP]

/-- Strictly increasing enumeration of `{i : Fin n | p i = true}`. -/
def embedP : {n : Nat} → (p : Fin n → Bool) → Fin (countP p) → Fin n
  | 0, _, i => Fin.elim0 i
  | n + 1, p, i =>
    let p' : Fin n → Bool := fun j => p j.castSucc
    if hlast : p (Fin.last n) = true then
      have hcnt : countP p = countP p' + 1 := by
        exact countP_succ_true p hlast
      let i' : Fin (countP p' + 1) := ⟨i.val, hcnt ▸ i.isLt⟩
      if hlt : i'.val < countP p' then
        (embedP p' ⟨i'.val, hlt⟩).castSucc
      else
        Fin.last n
    else
      have hcnt : countP p = countP p' := by
        have hf : p (Fin.last n) = false := by
          cases h : p (Fin.last n)
          · rfl
          · exact absurd h hlast
        exact countP_succ_false p hf
      (embedP p' ⟨i.val, hcnt ▸ i.isLt⟩).castSucc

theorem embedP_spec {n : Nat} (p : Fin n → Bool) (i : Fin (countP p)) :
    p (embedP p i) = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold embedP
    simp only
    split
    · rename_i hlast
      split
      · exact ih (fun j => p j.castSucc) _
      · exact hlast
    · exact ih (fun j => p j.castSucc) _

theorem embedP_strictMono {n : Nat} (p : Fin n → Bool) {i j : Fin (countP p)}
    (hij : i.val < j.val) : (embedP p i).val < (embedP p j).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold embedP
    simp only
    split
    · rename_i hlast
      split
      · rename_i hi
        split
        · rename_i hj
          simp only [Fin.val_castSucc]
          exact ih (fun k => p k.castSucc) hij
        · simp only [Fin.val_castSucc, Fin.val_last]
          exact (embedP (fun k => p k.castSucc) ⟨i.val, hi⟩).isLt
      · rename_i hi
        split
        · rename_i hj; omega
        · have hcnt : countP p = countP (fun k => p k.castSucc) + 1 := by
            exact countP_succ_true p hlast
          have : j.val < countP p := j.isLt
          omega
    · simp only [Fin.val_castSucc]
      exact ih (fun k => p k.castSucc) hij

theorem countP_true (n : Nat) : countP (fun _ : Fin n => true) = n := by
  unfold countP
  simp only [ite_true]
  rw [sumFin_const, Nat.mul_one]

theorem sumFin_split {k : Nat} (f : Fin k → Nat) (i0 : Fin k) :
    sumFin f = f i0 + sumFin (fun i : Fin k => if decide (i.val ≠ i0.val) then f i else 0) := by
  induction k with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    unfold sumFin
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hl : i0.val = k
    · have hi0 : i0 = Fin.last k := Fin.ext hl
      subst hi0
      simp only [Fin.val_last]
      have h1 : sumFin (fun i : Fin k => if decide (i.val ≠ k) then f i.castSucc else 0) =
                sumFin (fun i : Fin k => f i.castSucc) := by
        apply sumFin_congr; intro i
        have := i.isLt
        have hne : i.val ≠ k := by omega
        simp [hne]
      rw [h1]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega
    · have hlt : i0.val < k := by have := i0.isLt; omega
      have hne : k ≠ i0.val := by omega
      have hi0 : i0 = (⟨i0.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      have hih := ih (fun i => f i.castSucc) ⟨i0.val, hlt⟩
      simp only [hne, ne_eq, not_false_eq_true, decide_true, ite_true]
      have hfi : f (⟨i0.val, hlt⟩ : Fin k).castSucc = f i0 := congrArg f hi0.symm
      have hsub : sumFin (fun i : Fin k => if decide (i.val ≠ i0.val) then f i.castSucc else 0) =
                  sumFin (fun i : Fin k => if decide (i.val ≠ (⟨i0.val, hlt⟩ : Fin k).val) then f i.castSucc else 0) := rfl
      rw [hsub]
      omega

theorem sumFin_embedP {n : Nat} (p : Fin n → Bool) (g : Fin n → Nat) :
    sumFin (fun i : Fin (countP p) => g (embedP p i)) =
    sumFin (fun c : Fin n => if p c then g c else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p' : Fin n → Bool := fun j => p j.castSucc
    let g' : Fin n → Nat := fun j => g j.castSucc
    have hcast : ∀ (k1 k2 : Nat) (heq : k1 = k2) (f1 : Fin k1 → Nat) (f2 : Fin k2 → Nat),
        (∀ (x : Nat) (h1 : x < k1) (h2 : x < k2), f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) →
        sumFin f1 = sumFin f2 := by
      intro k1 k2 heq f1 f2 hf'
      subst heq
      exact sumFin_congr (fun x => hf' x.val x.isLt x.isLt)
    by_cases hlast : p (Fin.last n) = true
    · have hcnt : countP p = countP p' + 1 := countP_succ_true p hlast
      have hpt : ∀ (x : Nat) (h1 : x < countP p),
          embedP p ⟨x, h1⟩ =
            if hlt : x < countP p' then (embedP p' ⟨x, hlt⟩).castSucc else Fin.last n := by
        intro x h1
        rw [embedP]
        simp only [hlast, ↓reduceDIte]
        rfl
      have hstep : sumFin (fun i : Fin (countP p) => g (embedP p i)) =
                   sumFin (fun i : Fin (countP p' + 1) =>
                     if hlt : i.val < countP p' then g' (embedP p' ⟨i.val, hlt⟩) else g (Fin.last n)) := by
        apply hcast (countP p) (countP p' + 1) hcnt
        intro x h1 h2
        rw [hpt x h1]
        split <;> rfl
      rw [hstep]
      change sumFin (fun i : Fin (countP p') =>
               if hlt : i.val < countP p' then g' (embedP p' ⟨i.val, hlt⟩) else g (Fin.last n)) +
             (if hlt : (Fin.last (countP p')).val < countP p' then g' (embedP p' ⟨(Fin.last (countP p')).val, hlt⟩) else g (Fin.last n)) =
             sumFin (fun c : Fin n => if p' c then g' c else 0) + (if p (Fin.last n) then g (Fin.last n) else 0)
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, hlast, ite_true]
      have hleft : sumFin (fun i : Fin (countP p') =>
          if hlt : i.val < countP p' then g' (embedP p' ⟨i.val, hlt⟩) else g (Fin.last n)) =
          sumFin (fun i : Fin (countP p') => g' (embedP p' i)) := by
        apply sumFin_congr; intro i; simp only [i.isLt, ↓reduceDIte]
      rw [hleft, ih p' g']
    · have hf : p (Fin.last n) = false := by
        cases h : p (Fin.last n)
        · rfl
        · exact absurd h hlast
      have hcnt : countP p = countP p' := countP_succ_false p hf
      have hpt : ∀ (x : Nat) (h1 : x < countP p) (h2 : x < countP p'),
          embedP p ⟨x, h1⟩ = (embedP p' ⟨x, h2⟩).castSucc := by
        intro x h1 h2
        rw [embedP]
        simp only [hlast]
        rfl
      have hstep : sumFin (fun i : Fin (countP p) => g (embedP p i)) =
                   sumFin (fun i : Fin (countP p') => g' (embedP p' i)) := by
        apply hcast (countP p) (countP p') hcnt
        intro x h1 h2
        rw [hpt x h1 h2]
      rw [hstep, ih p' g']
      change sumFin (fun c : Fin n => if p' c then g' c else 0) =
             sumFin (fun c : Fin n => if p' c then g' c else 0) + (if p (Fin.last n) then g (Fin.last n) else 0)
      simp only [hf, Bool.false_eq_true, ite_false, Nat.add_zero]

theorem countP_ne {m : Nat} (r0 : Fin m) :
    countP (fun r : Fin m => decide (r.val ≠ r0.val)) = m - 1 := by
  have hcomp := countP_complement (fun r : Fin m => decide (r.val ≠ r0.val))
  have heq1 : countP (fun r : Fin m => !(decide (r.val ≠ r0.val))) = 1 := by
    unfold countP
    have hsim : ∀ r : Fin m,
        (if !(decide (r.val ≠ r0.val)) then 1 else 0) = (if r.val = r0.val then 1 else 0) := by
      intro r
      by_cases h : r.val = r0.val <;> simp [h]
    rw [sumFin_congr hsim]
    clear hsim hcomp
    induction m with
    | zero => exact Fin.elim0 r0
    | succ m ih =>
      unfold sumFin
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hl : r0.val = m
      · have hz : sumFin (fun i : Fin m => if i.val = r0.val then 1 else 0) = 0 := by
          have : ∀ i : Fin m, (if i.val = r0.val then 1 else 0) = 0 := by
            intro i; have := i.isLt; simp [show i.val ≠ r0.val by omega]
          rw [sumFin_congr this]; exact sumFin_zero
        rw [hz]; simp [hl]
      · have hlt : r0.val < m := by have := r0.isLt; omega
        have hne : m ≠ r0.val := by omega
        simp only [hne, ite_false, Nat.add_zero]
        exact ih ⟨r0.val, hlt⟩
  omega

/-! ## Submatrix Extraction & `K_{s,t}` Pullback -/

def submatrix {m n : Nat} (A : BinMatrix m n)
    (pr : Fin m → Bool) (pc : Fin n → Bool) : BinMatrix (countP pr) (countP pc) :=
  fun r c => A (embedP pr r) (embedP pc c)

theorem countOnes_submatrix {m n : Nat} (A : BinMatrix m n)
    (pr : Fin m → Bool) (pc : Fin n → Bool) :
    countOnes (submatrix A pr pc) =
    sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) := by
  unfold countOnes submatrix
  have h1 : ∀ r : Fin (countP pr),
      sumFin (fun c : Fin (countP pc) => if A (embedP pr r) (embedP pc c) then 1 else 0) =
      sumFin (fun c : Fin n => if pc c then (if A (embedP pr r) c then 1 else 0) else 0) := by
    intro r
    exact sumFin_embedP pc (fun c => if A (embedP pr r) c then 1 else 0)
  rw [sumFin_congr h1]
  exact sumFin_embedP pr (fun r => sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0))

theorem isK22Free_submatrix {m n : Nat} {A : BinMatrix m n} (hf : IsK22Free A)
    (pr : Fin m → Bool) (pc : Fin n → Bool) : IsK22Free (submatrix A pr pc) := by
  intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
  exact hf ⟨embedP pr r1, embedP pr r2, embedP pc c1, embedP pc c2,
            embedP_strictMono pr hr, embedP_strictMono pc hc, h11, h12, h21, h22⟩

theorem isK23Free_submatrix {m n : Nat} {A : BinMatrix m n} (hf : IsK23Free A)
    (pr : Fin m → Bool) (pc : Fin n → Bool) : IsK23Free (submatrix A pr pc) := by
  intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  exact hf ⟨embedP pr r1, embedP pr r2, embedP pc c1, embedP pc c2, embedP pc c3,
            embedP_strictMono pr hr, embedP_strictMono pc hc12, embedP_strictMono pc hc23,
            h11, h12, h13, h21, h22, h23⟩

theorem isK33Free_submatrix {m n : Nat} {A : BinMatrix m n} (hf : IsK33Free A)
    (pr : Fin m → Bool) (pc : Fin n → Bool) : IsK33Free (submatrix A pr pc) := by
  intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
         h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  exact hf ⟨embedP pr r1, embedP pr r2, embedP pr r3, embedP pc c1, embedP pc c2, embedP pc c3,
            embedP_strictMono pr hr12, embedP_strictMono pr hr23,
            embedP_strictMono pc hc12, embedP_strictMono pc hc23,
            h11, h12, h13, h21, h22, h23, h31, h32, h33⟩

/-- Neighborhood of row `r0` in a `K_{3,3}`-free matrix is `K_{2,3}`-free. -/
theorem isK23Free_row_neighborhood {m n : Nat} {A : BinMatrix m n} (hf : IsK33Free A) (r0 : Fin m) :
    IsK23Free (submatrix A (fun r => decide (r.val ≠ r0.val)) (fun c => A r0 c)) := by
  intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun c : Fin n => A r0 c
  let R1 := embedP pr r1
  let R2 := embedP pr r2
  let C1 := embedP pc c1
  let C2 := embedP pc c2
  let C3 := embedP pc c3
  have hR12 : R1.val < R2.val := embedP_strictMono pr hr
  have hC12 : C1.val < C2.val := embedP_strictMono pc hc12
  have hC23 : C2.val < C3.val := embedP_strictMono pc hc23
  have h01 : A r0 C1 = true := embedP_spec pc c1
  have h02 : A r0 C2 = true := embedP_spec pc c2
  have h03 : A r0 C3 = true := embedP_spec pc c3
  have hne1 : R1.val ≠ r0.val := of_decide_eq_true (embedP_spec pr r1)
  have hne2 : R2.val ≠ r0.val := of_decide_eq_true (embedP_spec pr r2)
  -- Order {r0, R1, R2} strictly
  by_cases h0a : r0.val < R1.val
  · exact hf ⟨r0, R1, R2, C1, C2, C3, h0a, hR12, hC12, hC23,
              h01, h02, h03, h11, h12, h13, h21, h22, h23⟩
  · by_cases h0b : r0.val < R2.val
    · exact hf ⟨R1, r0, R2, C1, C2, C3, by omega, h0b, hC12, hC23,
                h11, h12, h13, h01, h02, h03, h21, h22, h23⟩
    · exact hf ⟨R1, R2, r0, C1, C2, C3, hR12, by omega, hC12, hC23,
                h11, h12, h13, h21, h22, h23, h01, h02, h03⟩

/-- Neighborhood of column `c0` in a `K_{2,3}`-free matrix is `K_{2,2}`-free. -/
theorem isK22Free_col_neighborhood {m n : Nat} {A : BinMatrix m n} (hf : IsK23Free A) (c0 : Fin n) :
    IsK22Free (submatrix A (fun r => A r c0) (fun c => decide (c.val ≠ c0.val))) := by
  intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
  let pr := fun r : Fin m => A r c0
  let pc := fun c : Fin n => decide (c.val ≠ c0.val)
  let R1 := embedP pr r1
  let R2 := embedP pr r2
  let C1 := embedP pc c1
  let C2 := embedP pc c2
  have hR12 : R1.val < R2.val := embedP_strictMono pr hr
  have hC12 : C1.val < C2.val := embedP_strictMono pc hc
  have h10 : A R1 c0 = true := embedP_spec pr r1
  have h20 : A R2 c0 = true := embedP_spec pr r2
  have hne1 : C1.val ≠ c0.val := of_decide_eq_true (embedP_spec pc c1)
  have hne2 : C2.val ≠ c0.val := of_decide_eq_true (embedP_spec pc c2)
  by_cases h0a : c0.val < C1.val
  · exact hf ⟨R1, R2, c0, C1, C2, hR12, h0a, hC12, h10, h11, h12, h20, h21, h22⟩
  · by_cases h0b : c0.val < C2.val
    · exact hf ⟨R1, R2, C1, c0, C2, hR12, by omega, h0b, h11, h10, h12, h21, h20, h22⟩
    · exact hf ⟨R1, R2, C1, C2, c0, hR12, hC12, by omega, h11, h12, h10, h21, h22, h20⟩

/-- Neighborhood of row `r0` in a `K_{2,2}`-free matrix has at most 1 one per other row. -/
theorem k22_row_neighborhood_le {m n : Nat} {A : BinMatrix m n} (hf : IsK22Free A) (r0 : Fin m) :
    countOnes (submatrix A (fun r => decide (r.val ≠ r0.val)) (fun c => A r0 c)) ≤ m - 1 := by
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun c : Fin n => A r0 c
  have hcnt : countP pr = m - 1 := countP_ne r0
  rw [countOnes_eq_sum_rdeg]
  have hrow : ∀ r : Fin (countP pr), rdeg (submatrix A pr pc) r ≤ 1 := by
    intro r
    apply Nat.le_of_not_lt; intro hgt
    have hge2 : 2 ≤ sumFin (fun c : Fin (countP pc) => if submatrix A pr pc r c then 1 else 0) := by
      unfold rdeg at hgt; omega
    -- Extract two distinct columns with true
    have hex : ∀ {k : Nat} (g : Fin k → Bool),
        2 ≤ sumFin (fun c => if g c then 1 else 0) →
        ∃ c1 c2 : Fin k, c1.val < c2.val ∧ g c1 = true ∧ g c2 = true := by
      intro k g hg
      induction k with
      | zero => simp [sumFin] at hg
      | succ k ih =>
        unfold sumFin at hg
        cases hlast : g (Fin.last k)
        · simp [hlast] at hg
          obtain ⟨c1, c2, hlt, h1, h2⟩ := ih (fun c => g c.castSucc) hg
          exact ⟨c1.castSucc, c2.castSucc, hlt, h1, h2⟩
        · simp [hlast] at hg
          have hge1 : 1 ≤ sumFin (fun c : Fin k => if g c.castSucc then 1 else 0) := by omega
          have hex1 : ∀ {t : Nat} (q : Fin t → Bool),
              1 ≤ sumFin (fun c => if q c then 1 else 0) → ∃ c1 : Fin t, q c1 = true := by
            intro t q hq
            induction t with
            | zero => simp [sumFin] at hq
            | succ t ih1 =>
              unfold sumFin at hq
              cases hl : q (Fin.last t)
              · simp [hl] at hq
                obtain ⟨c1, hc1⟩ := ih1 (fun c => q c.castSucc) hq
                exact ⟨c1.castSucc, hc1⟩
              · exact ⟨Fin.last t, hl⟩
          obtain ⟨c1, hc1⟩ := hex1 (fun c => g c.castSucc) hge1
          exact ⟨c1.castSucc, Fin.last k, c1.isLt, hc1, hlast⟩
    obtain ⟨c1, c2, hc12, h1, h2⟩ := hex (fun c => submatrix A pr pc r c) hge2
    let R := embedP pr r
    let C1 := embedP pc c1
    let C2 := embedP pc c2
    have hne : R.val ≠ r0.val := of_decide_eq_true (embedP_spec pr r)
    have h01 : A r0 C1 = true := embedP_spec pc c1
    have h02 : A r0 C2 = true := embedP_spec pc c2
    have hC12 : C1.val < C2.val := embedP_strictMono pc hc12
    by_cases hlt : r0.val < R.val
    · exact hf ⟨r0, R, C1, C2, hlt, hC12, h01, h02, h1, h2⟩
    · exact hf ⟨R, r0, C1, C2, by omega, hC12, h1, h2, h01, h02⟩
  calc sumFin (rdeg (submatrix A pr pc)) ≤ countP pr * 1 := sumFin_le_const hrow
    _ = m - 1 := by rw [Nat.mul_one, hcnt]

/-- Neighborhood of row `r0` in a `K_{2,3}`-free matrix has at most 2 ones per other row. -/
theorem k23_row_neighborhood_le {m n : Nat} {A : BinMatrix m n} (hf : IsK23Free A) (r0 : Fin m) :
    countOnes (submatrix A (fun r => decide (r.val ≠ r0.val)) (fun c => A r0 c)) ≤ 2 * (m - 1) := by
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun c : Fin n => A r0 c
  have hcnt : countP pr = m - 1 := countP_ne r0
  rw [countOnes_eq_sum_rdeg]
  have hrow : ∀ r : Fin (countP pr), rdeg (submatrix A pr pc) r ≤ 2 := by
    intro r
    apply Nat.le_of_not_lt; intro hgt
    have hge3 : 3 ≤ sumFin (fun c : Fin (countP pc) => if submatrix A pr pc r c then 1 else 0) := by
      unfold rdeg at hgt; omega
    have hex1 : ∀ {t : Nat} (q : Fin t → Bool),
        1 ≤ sumFin (fun c => if q c then 1 else 0) → ∃ c1 : Fin t, q c1 = true := by
      intro t q hq
      induction t with
      | zero => simp [sumFin] at hq
      | succ t ih1 =>
        unfold sumFin at hq
        cases hl : q (Fin.last t)
        · simp [hl] at hq; obtain ⟨c1, hc1⟩ := ih1 (fun c => q c.castSucc) hq; exact ⟨c1.castSucc, hc1⟩
        · exact ⟨Fin.last t, hl⟩
    have hex2 : ∀ {t : Nat} (q : Fin t → Bool),
        2 ≤ sumFin (fun c => if q c then 1 else 0) →
        ∃ c1 c2 : Fin t, c1.val < c2.val ∧ q c1 = true ∧ q c2 = true := by
      intro t q hq
      induction t with
      | zero => simp [sumFin] at hq
      | succ t ih2 =>
        unfold sumFin at hq
        cases hl : q (Fin.last t)
        · simp [hl] at hq; obtain ⟨c1, c2, hlt, h1, h2⟩ := ih2 (fun c => q c.castSucc) hq
          exact ⟨c1.castSucc, c2.castSucc, hlt, h1, h2⟩
        · simp [hl] at hq; obtain ⟨c1, h1⟩ := hex1 (fun c => q c.castSucc) (by omega)
          exact ⟨c1.castSucc, Fin.last t, c1.isLt, h1, hl⟩
    have hex3 : ∀ {t : Nat} (q : Fin t → Bool),
        3 ≤ sumFin (fun c => if q c then 1 else 0) →
        ∃ c1 c2 c3 : Fin t, c1.val < c2.val ∧ c2.val < c3.val ∧
          q c1 = true ∧ q c2 = true ∧ q c3 = true := by
      intro t q hq
      induction t with
      | zero => simp [sumFin] at hq
      | succ t ih3 =>
        unfold sumFin at hq
        cases hl : q (Fin.last t)
        · simp [hl] at hq
          obtain ⟨c1, c2, c3, h12, h23, h1, h2, h3⟩ := ih3 (fun c => q c.castSucc) hq
          exact ⟨c1.castSucc, c2.castSucc, c3.castSucc, h12, h23, h1, h2, h3⟩
        · simp [hl] at hq
          obtain ⟨c1, c2, h12, h1, h2⟩ := hex2 (fun c => q c.castSucc) (by omega)
          exact ⟨c1.castSucc, c2.castSucc, Fin.last t, h12, c2.isLt, h1, h2, hl⟩
    obtain ⟨c1, c2, c3, hc12, hc23, h1, h2, h3⟩ := hex3 (fun c => submatrix A pr pc r c) hge3
    let R := embedP pr r
    let C1 := embedP pc c1; let C2 := embedP pc c2; let C3 := embedP pc c3
    have hne : R.val ≠ r0.val := of_decide_eq_true (embedP_spec pr r)
    have h01 : A r0 C1 = true := embedP_spec pc c1
    have h02 : A r0 C2 = true := embedP_spec pc c2
    have h03 : A r0 C3 = true := embedP_spec pc c3
    have hC12 : C1.val < C2.val := embedP_strictMono pc hc12
    have hC23 : C2.val < C3.val := embedP_strictMono pc hc23
    by_cases hlt : r0.val < R.val
    · exact hf ⟨r0, R, C1, C2, C3, hlt, hC12, hC23, h01, h02, h03, h1, h2, h3⟩
    · exact hf ⟨R, r0, C1, C2, C3, by omega, hC12, hC23, h1, h2, h3, h01, h02, h03⟩
  calc sumFin (rdeg (submatrix A pr pc)) ≤ countP pr * 2 := sumFin_le_const hrow
    _ = 2 * (m - 1) := by rw [hcnt, Nat.mul_comm]

/-! ## Row/Column Decomposition Identities -/

/-- Exact decomposition of `countOnes A` by splitting along row `r0`. -/
theorem countOnes_split_row {m n : Nat} (A : BinMatrix m n) (r0 : Fin m) :
    countOnes A =
      rdeg A r0 +
      countOnes (submatrix A (fun r => decide (r.val ≠ r0.val)) (fun c => A r0 c)) +
      countOnes (submatrix A (fun r => decide (r.val ≠ r0.val)) (fun c => !(A r0 c))) := by
  rw [countOnes_submatrix, countOnes_submatrix]
  have hcombine : ∀ r : Fin m,
      (if decide (r.val ≠ r0.val) then
         sumFin (fun c : Fin n => if A r0 c then (if A r c then 1 else 0) else 0) else 0) +
      (if decide (r.val ≠ r0.val) then
         sumFin (fun c : Fin n => if !(A r0 c) then (if A r c then 1 else 0) else 0) else 0) =
      (if decide (r.val ≠ r0.val) then rdeg A r else 0) := by
    intro r
    by_cases hne : r.val ≠ r0.val
    · simp only [hne, ne_eq, not_false_eq_true, decide_true, ite_true]
      rw [← sumFin_add]
      unfold rdeg
      apply sumFin_congr; intro c
      cases A r0 c <;> simp
    · simp [hne]
  rw [Nat.add_assoc, ← sumFin_add, sumFin_congr hcombine]
  rw [countOnes_eq_sum_rdeg, sumFin_split (rdeg A) r0]

/-- Exact row-neighborhood sum equals `∑_{c : A r0 c} (cdeg A c - 1)`. -/
theorem countOnes_row_neighborhood_eq {m n : Nat} (A : BinMatrix m n) (r0 : Fin m) :
    countOnes (submatrix A (fun r => decide (r.val ≠ r0.val)) (fun c => A r0 c)) =
    sumFin (fun c : Fin n => if A r0 c then cdeg A c - 1 else 0) := by
  rw [countOnes_submatrix]
  have h1 : ∀ r : Fin m,
      (if decide (r.val ≠ r0.val) then
        sumFin (fun c : Fin n => if A r0 c then (if A r c then 1 else 0) else 0) else 0) =
      sumFin (fun c : Fin n => if decide (r.val ≠ r0.val) then
        (if A r0 c then (if A r c then 1 else 0) else 0) else 0) := by
    intro r
    by_cases hne : r.val ≠ r0.val
    · simp [hne]
    · simp [hne]; exact sumFin_zero.symm
  rw [sumFin_congr h1, sumFin_comm]
  apply sumFin_congr; intro c
  cases hrc : A r0 c
  · simp only [Bool.false_eq_true, ite_false]
    have hz : ∀ r : Fin m, (if decide (r.val ≠ r0.val) then 0 else 0) = 0 := by
      intro r; split <;> rfl
    rw [sumFin_congr hz]; exact sumFin_zero
  · simp only [ite_true]
    have hc := sumFin_split (fun r : Fin m => if A r c then 1 else 0) r0
    change sumFin (fun r : Fin m => if decide (r.val ≠ r0.val) then (if A r c then 1 else 0) else 0) =
           cdeg A c - 1
    unfold cdeg
    rw [hc, hrc]; simp

/-- Exact column-neighborhood sum equals `∑_{r : A r c0} (rdeg A r - 1)`. -/
theorem countOnes_col_neighborhood_eq {m n : Nat} (A : BinMatrix m n) (c0 : Fin n) :
    countOnes (submatrix A (fun r => A r c0) (fun c => decide (c.val ≠ c0.val))) =
    sumFin (fun r : Fin m => if A r c0 then rdeg A r - 1 else 0) := by
  rw [countOnes_submatrix]
  apply sumFin_congr; intro r
  cases hrc : A r c0
  · simp
  · simp only [ite_true]
    have hr := sumFin_split (fun c : Fin n => if A r c then 1 else 0) c0
    unfold rdeg
    rw [hr, hrc]; simp

/-- Exact decomposition of `countOnes A` by splitting along column `c0`. -/
theorem countOnes_split_col {m n : Nat} (A : BinMatrix m n) (c0 : Fin n) :
    countOnes A =
      cdeg A c0 +
      countOnes (submatrix A (fun r => A r c0) (fun c => decide (c.val ≠ c0.val))) +
      countOnes (submatrix A (fun r => !(A r c0)) (fun c => decide (c.val ≠ c0.val))) := by
  let AT : BinMatrix n m := fun c r => A r c
  have h1 : countOnes A = countOnes AT := sumFin_comm (fun r c => if A r c then 1 else 0)
  have h2 : cdeg A c0 = rdeg AT c0 := rfl
  have h3 : countOnes (submatrix A (fun r => A r c0) (fun c => decide (c.val ≠ c0.val))) =
            countOnes (submatrix AT (fun c => decide (c.val ≠ c0.val)) (fun r => AT c0 r)) := by
    exact sumFin_comm _
  have h4 : countOnes (submatrix A (fun r => !(A r c0)) (fun c => decide (c.val ≠ c0.val))) =
            countOnes (submatrix AT (fun c => decide (c.val ≠ c0.val)) (fun r => !(AT c0 r))) := by
    exact sumFin_comm _
  rw [h1, h2, h3, h4]
  exact countOnes_split_row AT c0

/-! ## Roman's Double-Sum Identity & Integer Jensen Convexity -/

theorem roman_row_sum_eq {m n : Nat} (A : BinMatrix m n) :
    sumFin (fun r : Fin m => sumFin (fun c : Fin n => if A r c then cdeg A c - 1 else 0)) =
    sumFin (fun c : Fin n => cdeg A c * (cdeg A c - 1)) := by
  rw [sumFin_comm]
  apply sumFin_congr; intro c
  have h : ∀ r : Fin m, (if A r c then cdeg A c - 1 else 0) =
                        (if A r c then 1 else 0) * (cdeg A c - 1) := by
    intro r; cases A r c <;> simp
  rw [sumFin_congr h]
  have hmr : ∀ {k : Nat} (f : Fin k → Nat) (a : Nat),
      sumFin (fun i => f i * a) = sumFin f * a := by
    intro k f a
    induction k with
    | zero => simp [sumFin]
    | succ k ih => unfold sumFin; simp only; rw [ih (fun i => f i.castSucc), Nat.add_mul]
  rw [hmr]
  rfl

theorem roman_col_sum_eq {m n : Nat} (A : BinMatrix m n) :
    sumFin (fun c : Fin n => sumFin (fun r : Fin m => if A r c then rdeg A r - 1 else 0)) =
    sumFin (fun r : Fin m => rdeg A r * (rdeg A r - 1)) := by
  let AT : BinMatrix n m := fun c r => A r c
  exact roman_row_sum_eq AT

/-- Pure-Nat integer Jensen inequality for `x * (x - 1)`: exact at `x = q` and `x = q + 1`. -/
theorem quad_jensen_point (q x : Nat) :
    2 * q * x ≤ x * (x - 1) + q * (q + 1) := by
  have hstep : ∀ t : Nat, (t + 1) * t = t * (t - 1) + 2 * t := by
    intro t
    cases t with
    | zero => rfl
    | succ t =>
      simp only [Nat.add_sub_cancel]
      have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * (t + 1) + (t + 1) := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
  have hbase : ∀ r : Nat, 2 * r * r = r * (r - 1) + r * (r + 1) := by
    intro r
    cases r with
    | zero => rfl
    | succ r =>
      simp only [Nat.add_sub_cancel]
      have h1 : 2 * (r + 1) * (r + 1) = (r + 1) * (r + 1) + (r + 1) * (r + 1) := by
        have : 2 * (r + 1) = (r + 1) + (r + 1) := by omega
        rw [this, Nat.add_mul]
      have h2 : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3 : (r + 1) * (r + 1 + 1) = (r + 1) * (r + 1) + (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
  cases Nat.le_total q x with
  | inl h =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rw [Nat.add_zero, hbase q]; exact Nat.le_refl _
    | succ d ih =>
      have hrew : q + (d + 1) = (q + d) + 1 := by omega
      rw [hrew, Nat.add_sub_cancel, hstep (q + d), Nat.mul_add, Nat.mul_one]
      have hinc : 2 * q ≤ 2 * (q + d) := by omega
      omega
  | inr hle =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d generalizing x with
    | zero => rw [Nat.add_zero, hbase x]; exact Nat.le_refl _
    | succ d ih =>
      have hprev := ih (x + 1)
      have hrew : x + (d + 1) = x + 1 + d := by omega
      rw [hrew]
      have hstep' := hstep x
      have hmul : 2 * (x + 1 + d) * (x + 1) = 2 * (x + 1 + d) * x + 2 * (x + 1 + d) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hsub : x + 1 - 1 = x := by omega
      rw [hsub, hstep', hmul] at hprev
      have hdec : 2 * x ≤ 2 * (x + 1 + d) := by omega
      omega

theorem sumFin_quad_jensen {k : Nat} (f : Fin k → Nat) (q : Nat) :
    2 * q * sumFin f ≤ sumFin (fun i => f i * (f i - 1)) + k * (q * (q + 1)) := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin
    simp only
    have h1 := ih (fun i => f i.castSucc)
    have h2 := quad_jensen_point q (f (Fin.last k))
    have h3 : (k + 1) * (q * (q + 1)) = k * (q * (q + 1)) + q * (q + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add, h3]
    omega

/-- Pure-Nat integer Jensen inequality for `x * (x - 1) * (x - 2)`: exact at `x = q` and `x = q + 1`. -/
theorem cubic_jensen_point (q x : Nat) :
    3 * q * (q - 1) * x ≤ x * (x - 1) * (x - 2) + 2 * (q + 1) * q * (q - 1) := by
  have hstep : ∀ t : Nat, (t + 1) * t * (t - 1) = t * (t - 1) * (t - 2) + 3 * t * (t - 1) := by
    intro t
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => rfl
      | succ t =>
        simp only [Nat.add_sub_cancel]
        have h1 : t + 2 - 2 = t := by omega
        rw [h1]
        have h2 : (t + 3) * (t + 2) * (t + 1) = ((t + 2) * (t + 1)) * (t + 3) := by
          rw [Nat.mul_comm (t + 3) (t + 2), Nat.mul_assoc, Nat.mul_comm (t + 3) (t + 1), ← Nat.mul_assoc]
        rw [h2, Nat.mul_add]
        have h3 : (t + 2) * (t + 1) * 3 = 3 * (t + 2) * (t + 1) := by
          rw [Nat.mul_comm _ 3, Nat.mul_assoc]
        rw [h3]
  have hbase : ∀ r : Nat, 3 * r * (r - 1) * r = r * (r - 1) * (r - 2) + 2 * (r + 1) * r * (r - 1) := by
    intro r
    cases r with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => rfl
      | succ r =>
        simp only [Nat.add_sub_cancel]
        have h1 : r + 2 - 2 = r := by omega
        rw [h1]
        have hl : 3 * (r + 2) * (r + 1) * (r + 2) = ((r + 2) * (r + 1)) * (3 * (r + 2)) := by
          rw [Nat.mul_assoc 3 (r + 2) (r + 1), Nat.mul_comm 3 ((r + 2) * (r + 1)), Nat.mul_assoc]
        have hr : 2 * (r + 3) * (r + 2) * (r + 1) = ((r + 2) * (r + 1)) * (2 * (r + 3)) := by
          rw [Nat.mul_assoc (2 * (r + 3)) (r + 2) (r + 1), Nat.mul_comm (2 * (r + 3)) ((r + 2) * (r + 1))]
        rw [hl, hr, ← Nat.mul_add]
        congr 1; omega
  cases Nat.le_total q x with
  | inl h =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rw [Nat.add_zero, hbase q]; exact Nat.le_refl _
    | succ d ih =>
      have hinc : 3 * q * (q - 1) ≤ 3 * (q + d) * (q + d - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
      have hrew : q + (d + 1) = (q + d) + 1 := by omega
      rw [hrew]
      have hsub1 : q + d + 1 - 1 = q + d := by omega
      have hsub2 : q + d + 1 - 2 = q + d - 1 := by omega
      rw [hsub1, hsub2, hstep (q + d), Nat.mul_add, Nat.mul_one]
      omega
  | inr hle =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d generalizing x with
    | zero => rw [Nat.add_zero, hbase x]; exact Nat.le_refl _
    | succ d ih =>
      have hprev := ih (x + 1)
      have hrew : x + (d + 1) = x + 1 + d := by omega
      rw [hrew]
      have hdec : 3 * x * (x - 1) ≤ 3 * (x + 1 + d) * (x + 1 + d - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
      have hsub1 : x + 1 - 1 = x := by omega
      have hsub2 : x + 1 - 2 = x - 1 := by omega
      have hmul : 3 * (x + 1 + d) * (x + 1 + d - 1) * (x + 1) =
                  3 * (x + 1 + d) * (x + 1 + d - 1) * x + 3 * (x + 1 + d) * (x + 1 + d - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hsub1, hsub2, hstep x, hmul] at hprev
      omega

theorem sumFin_cubic_jensen {k : Nat} (f : Fin k → Nat) (q : Nat) :
    3 * q * (q - 1) * sumFin f ≤
      sumFin (fun i => f i * (f i - 1) * (f i - 2)) + k * (2 * (q + 1) * q * (q - 1)) := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin
    simp only
    have h1 := ih (fun i => f i.castSucc)
    have h2 := cubic_jensen_point q (f (Fin.last k))
    have h3 : (k + 1) * (2 * (q + 1) * q * (q - 1)) =
              k * (2 * (q + 1) * q * (q - 1)) + 2 * (q + 1) * q * (q - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add, h3]
    omega

/-! ## Kővári–Sós–Turán Double Counting (Ordered Pairs & Triples) -/

/-- Number of ordered pairs `(i, j)` with `i < j` where `p i = p j = true` equals `c * (c - 1) / 2` (so `2 ×` equals `c * (c - 1)`). -/
def sumPairs {n : Nat} (f : Fin n → Fin n → Nat) : Nat :=
  sumFin (fun c1 : Fin n => sumFin (fun c2 : Fin n => if c1.val < c2.val then f c1 c2 else 0))

def sumTriples {n : Nat} (f : Fin n → Fin n → Fin n → Nat) : Nat :=
  sumFin (fun c1 : Fin n => sumFin (fun c2 : Fin n => sumFin (fun c3 : Fin n =>
    if c1.val < c2.val ∧ c2.val < c3.val then f c1 c2 c3 else 0)))

theorem two_mul_sumPairs_bool {n : Nat} (p : Fin n → Bool) :
    2 * sumPairs (fun c1 c2 => if p c1 && p c2 then 1 else 0) = countP p * (countP p - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p' : Fin n → Bool := fun c => p c.castSucc
    have h1 : sumPairs (fun c1 c2 : Fin (n + 1) => if p c1 && p c2 then 1 else 0) =
              sumPairs (fun c1 c2 : Fin n => if p' c1 && p' c2 then 1 else 0) +
              (if p (Fin.last n) then countP p' else 0) := by
      unfold sumPairs
      have hlast0 : sumFin (fun c2 : Fin (n + 1) =>
          if (Fin.last n).val < c2.val then (if p (Fin.last n) && p c2 then 1 else 0) else 0) = 0 := by
        have hz : ∀ c2 : Fin (n + 1),
            (if (Fin.last n).val < c2.val then (if p (Fin.last n) && p c2 then 1 else 0) else 0) = 0 := by
          intro c2; have := c2.isLt; simp [show ¬(n < c2.val) by omega]
        rw [sumFin_congr hz]; exact sumFin_zero
      change sumFin (fun c1 : Fin n => sumFin (fun c2 : Fin (n + 1) =>
              if c1.val < c2.val then (if p c1.castSucc && p c2 then 1 else 0) else 0)) +
             sumFin (fun c2 : Fin (n + 1) =>
              if (Fin.last n).val < c2.val then (if p (Fin.last n) && p c2 then 1 else 0) else 0) = _
      rw [hlast0, Nat.add_zero]
      have hinner : ∀ c1 : Fin n,
          sumFin (fun c2 : Fin (n + 1) =>
            if c1.val < c2.val then (if p c1.castSucc && p c2 then 1 else 0) else 0) =
          sumFin (fun c2 : Fin n =>
            if c1.val < c2.val then (if p' c1 && p' c2 then 1 else 0) else 0) +
          (if p c1.castSucc && p (Fin.last n) then 1 else 0) := by
        intro c1
        change sumFin (fun c2 : Fin n =>
                 if c1.val < c2.castSucc.val then (if p c1.castSucc && p c2.castSucc then 1 else 0) else 0) +
               (if c1.val < (Fin.last n).val then (if p c1.castSucc && p (Fin.last n) then 1 else 0) else 0) = _
        simp only [Fin.val_castSucc, Fin.val_last, c1.isLt, ite_true]
        rfl
      rw [sumFin_congr hinner, sumFin_add]
      congr 1
      cases hl : p (Fin.last n)
      · simp only [Bool.and_false, Bool.false_eq_true, ite_false]; exact sumFin_zero
      · simp only [Bool.and_true, ite_true]; rfl
    rw [h1, Nat.mul_add, ih p']
    have hcp : countP p = countP p' + (if p (Fin.last n) then 1 else 0) := rfl
    rw [hcp]
    cases p (Fin.last n)
    · simp
    · simp only [ite_true, Nat.add_sub_cancel]
      cases countP p' with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega

theorem six_mul_sumTriples_bool {n : Nat} (p : Fin n → Bool) :
    6 * sumTriples (fun c1 c2 c3 => if p c1 && p c2 && p c3 then 1 else 0) =
    countP p * (countP p - 1) * (countP p - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p' : Fin n → Bool := fun c => p c.castSucc
    have h1 : sumTriples (fun c1 c2 c3 : Fin (n + 1) => if p c1 && p c2 && p c3 then 1 else 0) =
              sumTriples (fun c1 c2 c3 : Fin n => if p' c1 && p' c2 && p' c3 then 1 else 0) +
              (if p (Fin.last n) then sumPairs (fun c1 c2 : Fin n => if p' c1 && p' c2 then 1 else 0) else 0) := by
      unfold sumTriples sumPairs
      have hlast0 : sumFin (fun c2 : Fin (n + 1) => sumFin (fun c3 : Fin (n + 1) =>
          if (Fin.last n).val < c2.val ∧ c2.val < c3.val then
            (if p (Fin.last n) && p c2 && p c3 then 1 else 0) else 0)) = 0 := by
        have hz : ∀ c2 : Fin (n + 1), sumFin (fun c3 : Fin (n + 1) =>
            if (Fin.last n).val < c2.val ∧ c2.val < c3.val then
              (if p (Fin.last n) && p c2 && p c3 then 1 else 0) else 0) = 0 := by
          intro c2
          have hz2 : ∀ c3 : Fin (n + 1),
              (if (Fin.last n).val < c2.val ∧ c2.val < c3.val then
                (if p (Fin.last n) && p c2 && p c3 then 1 else 0) else 0) = 0 := by
            intro c3; have := c2.isLt; simp [show ¬(n < c2.val ∧ c2.val < c3.val) by omega]
          rw [sumFin_congr hz2]; exact sumFin_zero
        rw [sumFin_congr hz]; exact sumFin_zero
      change sumFin (fun c1 : Fin n => sumFin (fun c2 : Fin (n + 1) => sumFin (fun c3 : Fin (n + 1) =>
              if c1.val < c2.val ∧ c2.val < c3.val then (if p c1.castSucc && p c2 && p c3 then 1 else 0) else 0))) +
             sumFin (fun c2 : Fin (n + 1) => sumFin (fun c3 : Fin (n + 1) =>
              if (Fin.last n).val < c2.val ∧ c2.val < c3.val then (if p (Fin.last n) && p c2 && p c3 then 1 else 0) else 0)) = _
      rw [hlast0, Nat.add_zero]
      have hmid : ∀ c1 : Fin n,
          sumFin (fun c2 : Fin (n + 1) => sumFin (fun c3 : Fin (n + 1) =>
            if c1.val < c2.val ∧ c2.val < c3.val then (if p c1.castSucc && p c2 && p c3 then 1 else 0) else 0)) =
          sumFin (fun c2 : Fin n => sumFin (fun c3 : Fin n =>
            if c1.val < c2.val ∧ c2.val < c3.val then (if p' c1 && p' c2 && p' c3 then 1 else 0) else 0)) +
          sumFin (fun c2 : Fin n => if c1.val < c2.val then (if p' c1 && p' c2 && p (Fin.last n) then 1 else 0) else 0) := by
        intro c1
        have hlast2 : sumFin (fun c3 : Fin (n + 1) =>
            if c1.val < (Fin.last n).val ∧ (Fin.last n).val < c3.val then
              (if p c1.castSucc && p (Fin.last n) && p c3 then 1 else 0) else 0) = 0 := by
          have hz3 : ∀ c3 : Fin (n + 1),
              (if c1.val < (Fin.last n).val ∧ (Fin.last n).val < c3.val then
                (if p c1.castSucc && p (Fin.last n) && p c3 then 1 else 0) else 0) = 0 := by
            intro c3; have := c3.isLt
            have hnot : ¬(c1.val < (Fin.last n).val ∧ (Fin.last n).val < c3.val) := by
              simp only [Fin.val_last]; omega
            exact ite_eq_right hnot
          rw [sumFin_congr hz3]; exact sumFin_zero
        change sumFin (fun c2 : Fin n => sumFin (fun c3 : Fin (n + 1) =>
                if c1.val < c2.val ∧ c2.val < c3.val then (if p c1.castSucc && p c2.castSucc && p c3 then 1 else 0) else 0)) +
               sumFin (fun c3 : Fin (n + 1) =>
                if c1.val < (Fin.last n).val ∧ (Fin.last n).val < c3.val then (if p c1.castSucc && p (Fin.last n) && p c3 then 1 else 0) else 0) = _
        rw [hlast2, Nat.add_zero]
        have hin : ∀ c2 : Fin n,
            sumFin (fun c3 : Fin (n + 1) =>
              if c1.val < c2.val ∧ c2.val < c3.val then (if p c1.castSucc && p c2.castSucc && p c3 then 1 else 0) else 0) =
            sumFin (fun c3 : Fin n =>
              if c1.val < c2.val ∧ c2.val < c3.val then (if p' c1 && p' c2 && p' c3 then 1 else 0) else 0) +
            (if c1.val < c2.val then (if p' c1 && p' c2 && p (Fin.last n) then 1 else 0) else 0) := by
          intro c2
          change sumFin (fun c3 : Fin n =>
                   if c1.val < c2.val ∧ c2.val < c3.castSucc.val then (if p c1.castSucc && p c2.castSucc && p c3.castSucc then 1 else 0) else 0) +
                 (if c1.val < c2.val ∧ c2.val < (Fin.last n).val then (if p c1.castSucc && p c2.castSucc && p (Fin.last n) then 1 else 0) else 0) = _
          simp only [Fin.val_castSucc, Fin.val_last, c2.isLt, and_true]
          rfl
        rw [sumFin_congr hin, sumFin_add]
      rw [sumFin_congr hmid, sumFin_add]
      congr 1
      cases hl : p (Fin.last n)
      · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
        have hz : ∀ c1 : Fin n, sumFin (fun c2 : Fin n => if c1.val < c2.val then 0 else 0) = 0 := by
          intro c1
          have hz2 : ∀ c2 : Fin n, (if c1.val < c2.val then 0 else 0) = 0 := fun c2 => by split <;> rfl
          rw [sumFin_congr hz2]; exact sumFin_zero
        rw [sumFin_congr hz]; exact sumFin_zero
      · simp only [Bool.and_true, ite_true]
    rw [h1, Nat.mul_add, ih p']
    have hcp : countP p = countP p' + (if p (Fin.last n) then 1 else 0) := rfl
    rw [hcp]
    cases p (Fin.last n)
    · simp
    · simp only [ite_true]
      have hp2 := two_mul_sumPairs_bool p'
      have hmul : 6 * sumPairs (fun c1 c2 => if p' c1 && p' c2 then 1 else 0) =
                  3 * (countP p' * (countP p' - 1)) := by omega
      rw [hmul]
      cases countP p' with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp
        | succ k =>
          have hs1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
          have hs2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
          have hs3 : k + 1 + 1 - 1 = k + 1 := by omega
          have hs4 : k + 1 + 1 - 2 = k := by omega
          rw [hs1, hs2, hs3, hs4]
          have h2 : (k + 3) * (k + 2) * (k + 1) = ((k + 2) * (k + 1)) * (k + 3) := by
            rw [Nat.mul_comm (k + 3) (k + 2), Nat.mul_assoc, Nat.mul_comm (k + 3) (k + 1), ← Nat.mul_assoc]
          have h3 : 3 * ((k + 2) * (k + 1)) = ((k + 2) * (k + 1)) * 3 := Nat.mul_comm _ _
          rw [h2, h3, ← Nat.mul_add]

theorem two_mul_sumPairs_one (n : Nat) :
    2 * sumPairs (fun _ _ : Fin n => 1) = n * (n - 1) := by
  have h := two_mul_sumPairs_bool (fun _ : Fin n => true)
  have hcp : countP (fun _ : Fin n => true) = n := by
    unfold countP; simp only [ite_true]; rw [sumFin_const, Nat.mul_one]
  simpa [hcp] using h

theorem six_mul_sumTriples_one (n : Nat) :
    6 * sumTriples (fun _ _ _ : Fin n => 1) = n * (n - 1) * (n - 2) := by
  have h := six_mul_sumTriples_bool (fun _ : Fin n => true)
  have hcp : countP (fun _ : Fin n => true) = n := by
    unfold countP; simp only [ite_true]; rw [sumFin_const, Nat.mul_one]
  simpa [hcp] using h

theorem sumFin_sumPairs_comm {m n : Nat} (f : Fin m → Fin n → Fin n → Nat) :
    sumFin (fun r : Fin m => sumPairs (fun c1 c2 => f r c1 c2)) =
    sumPairs (fun c1 c2 => sumFin (fun r : Fin m => f r c1 c2)) := by
  unfold sumPairs
  rw [sumFin_comm]
  apply sumFin_congr; intro c1
  rw [sumFin_comm]
  apply sumFin_congr; intro c2
  by_cases h : c1.val < c2.val
  · simp [h]
  · simp [h]; exact sumFin_zero

theorem sumFin_sumTriples_comm {m n : Nat} (f : Fin m → Fin n → Fin n → Fin n → Nat) :
    sumFin (fun r : Fin m => sumTriples (fun c1 c2 c3 => f r c1 c2 c3)) =
    sumTriples (fun c1 c2 c3 => sumFin (fun r : Fin m => f r c1 c2 c3)) := by
  unfold sumTriples
  rw [sumFin_comm]
  apply sumFin_congr; intro c1
  rw [sumFin_comm]
  apply sumFin_congr; intro c2
  rw [sumFin_comm]
  apply sumFin_congr; intro c3
  by_cases h : c1.val < c2.val ∧ c2.val < c3.val
  · simp [h]
  · simp [h]; exact sumFin_zero

theorem sumPairs_le {n : Nat} {f g : Fin n → Fin n → Nat}
    (h : ∀ c1 c2, c1.val < c2.val → f c1 c2 ≤ g c1 c2) :
    sumPairs f ≤ sumPairs g := by
  unfold sumPairs
  apply sumFin_le_sumFin; intro c1
  apply sumFin_le_sumFin; intro c2
  by_cases hlt : c1.val < c2.val
  · simp [hlt]; exact h c1 c2 hlt
  · simp [hlt]

theorem sumTriples_le {n : Nat} {f g : Fin n → Fin n → Fin n → Nat}
    (h : ∀ c1 c2 c3, c1.val < c2.val → c2.val < c3.val → f c1 c2 c3 ≤ g c1 c2 c3) :
    sumTriples f ≤ sumTriples g := by
  unfold sumTriples
  apply sumFin_le_sumFin; intro c1
  apply sumFin_le_sumFin; intro c2
  apply sumFin_le_sumFin; intro c3
  by_cases hlt : c1.val < c2.val ∧ c2.val < c3.val
  · simp [hlt]; exact h c1 c2 c3 hlt.1 hlt.2
  · simp [hlt]

/-- Helper: if `countP q ≥ 2`, there exist `i1 < i2` with `q i1 = true` and `q i2 = true`. -/
theorem exists_two_true {k : Nat} {q : Fin k → Bool} (h : 2 ≤ countP q) :
    ∃ i1 i2 : Fin k, i1.val < i2.val ∧ q i1 = true ∧ q i2 = true := by
  have hex1 : ∀ {t : Nat} {p : Fin t → Bool}, 1 ≤ countP p → ∃ i : Fin t, p i = true := by
    intro t p hp
    induction t with
    | zero => simp [countP, sumFin] at hp
    | succ t ih =>
      unfold countP sumFin at hp
      cases hl : p (Fin.last t)
      · simp [hl] at hp; obtain ⟨i, hi⟩ := ih hp; exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last t, hl⟩
  induction k with
  | zero => simp [countP, sumFin] at h
  | succ k ih =>
    unfold countP sumFin at h
    cases hl : q (Fin.last k)
    · simp [hl] at h
      obtain ⟨i1, i2, hlt, h1, h2⟩ := ih h
      exact ⟨i1.castSucc, i2.castSucc, hlt, h1, h2⟩
    · simp [hl] at h
      obtain ⟨i1, h1⟩ := hex1 (p := fun i : Fin k => q i.castSucc) (by unfold countP; omega)
      exact ⟨i1.castSucc, Fin.last k, i1.isLt, h1, hl⟩

/-- Helper: if `countP q ≥ 3`, there exist `i1 < i2 < i3` with `q = true`. -/
theorem exists_three_true {k : Nat} {q : Fin k → Bool} (h : 3 ≤ countP q) :
    ∃ i1 i2 i3 : Fin k, i1.val < i2.val ∧ i2.val < i3.val ∧
      q i1 = true ∧ q i2 = true ∧ q i3 = true := by
  induction k with
  | zero => simp [countP, sumFin] at h
  | succ k ih =>
    unfold countP sumFin at h
    cases hl : q (Fin.last k)
    · simp [hl] at h
      obtain ⟨i1, i2, i3, h12, h23, h1, h2, h3⟩ := ih h
      exact ⟨i1.castSucc, i2.castSucc, i3.castSucc, h12, h23, h1, h2, h3⟩
    · simp [hl] at h
      obtain ⟨i1, i2, h12, h1, h2⟩ := exists_two_true (q := fun i : Fin k => q i.castSucc) (by unfold countP; omega)
      exact ⟨i1.castSucc, i2.castSucc, Fin.last k, h12, i2.isLt, h1, h2, hl⟩

/-- KST Double Counting for `K_{2,2}`: `∑ r, rdeg r * (rdeg r - 1) ≤ n * (n - 1)`. -/
theorem kst_k22_rows {m n : Nat} {A : BinMatrix m n} (hf : IsK22Free A) :
    sumFin (fun r : Fin m => rdeg A r * (rdeg A r - 1)) ≤ n * (n - 1) := by
  have h1 : ∀ r : Fin m, rdeg A r * (rdeg A r - 1) =
            2 * sumPairs (fun c1 c2 => if A r c1 && A r c2 then 1 else 0) :=
    fun r => (two_mul_sumPairs_bool (fun c => A r c)).symm
  rw [sumFin_congr h1, sumFin_mul_left, sumFin_sumPairs_comm, ← two_mul_sumPairs_one n]
  apply Nat.mul_le_mul_left 2
  apply sumPairs_le
  intro c1 c2 hc12
  apply Nat.le_of_not_lt; intro hgt
  have hge2 : 2 ≤ countP (fun r : Fin m => A r c1 && A r c2) := by
    unfold countP; exact hgt
  obtain ⟨r1, r2, hr12, h1, h2⟩ := exists_two_true hge2
  rw [Bool.and_eq_true] at h1 h2
  exact hf ⟨r1, r2, c1, c2, hr12, hc12, h1.1, h1.2, h2.1, h2.2⟩

/-- KST Double Counting for `K_{2,3}` (rows): `∑ r, rdeg r * (rdeg r - 1) * (rdeg r - 2) ≤ n * (n - 1) * (n - 2)`. -/
theorem kst_k23_rows {m n : Nat} {A : BinMatrix m n} (hf : IsK23Free A) :
    sumFin (fun r : Fin m => rdeg A r * (rdeg A r - 1) * (rdeg A r - 2)) ≤ n * (n - 1) * (n - 2) := by
  have h1 : ∀ r : Fin m, rdeg A r * (rdeg A r - 1) * (rdeg A r - 2) =
            6 * sumTriples (fun c1 c2 c3 => if A r c1 && A r c2 && A r c3 then 1 else 0) :=
    fun r => (six_mul_sumTriples_bool (fun c => A r c)).symm
  rw [sumFin_congr h1, sumFin_mul_left, sumFin_sumTriples_comm, ← six_mul_sumTriples_one n]
  apply Nat.mul_le_mul_left 6
  apply sumTriples_le
  intro c1 c2 c3 hc12 hc23
  apply Nat.le_of_not_lt; intro hgt
  have hge2 : 2 ≤ countP (fun r : Fin m => A r c1 && A r c2 && A r c3) := by
    unfold countP; exact hgt
  obtain ⟨r1, r2, hr12, h1, h2⟩ := exists_two_true hge2
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1 h2
  exact hf ⟨r1, r2, c1, c2, c3, hr12, hc12, hc23, h1.1.1, h1.1.2, h1.2, h2.1.1, h2.1.2, h2.2⟩

/-- KST Double Counting for `K_{2,3}` (cols): `∑ c, cdeg c * (cdeg c - 1) ≤ 2 * (m * (m - 1))`. -/
theorem kst_k23_cols {m n : Nat} {A : BinMatrix m n} (hf : IsK23Free A) :
    sumFin (fun c : Fin n => cdeg A c * (cdeg A c - 1)) ≤ 2 * (m * (m - 1)) := by
  have h1 : ∀ c : Fin n, cdeg A c * (cdeg A c - 1) =
            2 * sumPairs (fun r1 r2 => if A r1 c && A r2 c then 1 else 0) :=
    fun c => (two_mul_sumPairs_bool (fun r => A r c)).symm
  rw [sumFin_congr h1, sumFin_mul_left, sumFin_sumPairs_comm, ← two_mul_sumPairs_one m]
  have hle : sumPairs (fun r1 r2 : Fin m => sumFin (fun c : Fin n => if A r1 c && A r2 c then 1 else 0)) ≤
             sumPairs (fun _ _ : Fin m => 2) := by
    apply sumPairs_le
    intro r1 r2 hr12
    apply Nat.le_of_not_lt; intro hgt
    have hge3 : 3 ≤ countP (fun c : Fin n => A r1 c && A r2 c) := by
      unfold countP; exact hgt
    obtain ⟨c1, c2, c3, hc12, hc23, h1, h2, h3⟩ := exists_three_true hge3
    rw [Bool.and_eq_true] at h1 h2 h3
    exact hf ⟨r1, r2, c1, c2, c3, hr12, hc12, hc23, h1.1, h2.1, h3.1, h1.2, h2.2, h3.2⟩
  have h2 : sumPairs (fun _ _ : Fin m => 2) = 2 * sumPairs (fun _ _ : Fin m => 1) := by
    unfold sumPairs
    have : ∀ r1 : Fin m, sumFin (fun r2 : Fin m => if r1.val < r2.val then 2 else 0) =
                         2 * sumFin (fun r2 : Fin m => if r1.val < r2.val then 1 else 0) := by
      intro r1
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro r2; split <;> simp
    rw [sumFin_congr this, sumFin_mul_left]
  rw [h2] at hle
  omega

/-- KST Double Counting for `K_{3,3}` (rows): `∑ r, rdeg r * (rdeg r - 1) * (rdeg r - 2) ≤ 2 * (n * (n - 1) * (n - 2))`. -/
theorem kst_k33_rows {m n : Nat} {A : BinMatrix m n} (hf : IsK33Free A) :
    sumFin (fun r : Fin m => rdeg A r * (rdeg A r - 1) * (rdeg A r - 2)) ≤ 2 * (n * (n - 1) * (n - 2)) := by
  have h1 : ∀ r : Fin m, rdeg A r * (rdeg A r - 1) * (rdeg A r - 2) =
            6 * sumTriples (fun c1 c2 c3 => if A r c1 && A r c2 && A r c3 then 1 else 0) :=
    fun r => (six_mul_sumTriples_bool (fun c => A r c)).symm
  rw [sumFin_congr h1, sumFin_mul_left, sumFin_sumTriples_comm, ← six_mul_sumTriples_one n]
  have hle : sumTriples (fun c1 c2 c3 : Fin n => sumFin (fun r : Fin m => if A r c1 && A r c2 && A r c3 then 1 else 0)) ≤
             sumTriples (fun _ _ _ : Fin n => 2) := by
    apply sumTriples_le
    intro c1 c2 c3 hc12 hc23
    apply Nat.le_of_not_lt; intro hgt
    have hge3 : 3 ≤ countP (fun r : Fin m => A r c1 && A r c2 && A r c3) := by
      unfold countP; exact hgt
    obtain ⟨r1, r2, r3, hr12, hr23, h1, h2, h3⟩ := exists_three_true hge3
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1 h2 h3
    exact hf ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
              h1.1.1, h1.1.2, h1.2, h2.1.1, h2.1.2, h2.2, h3.1.1, h3.1.2, h3.2⟩
  have h2 : sumTriples (fun _ _ _ : Fin n => 2) = 2 * sumTriples (fun _ _ _ : Fin n => 1) := by
    unfold sumTriples
    have : ∀ c1 : Fin n, sumFin (fun c2 : Fin n => sumFin (fun c3 : Fin n =>
             if c1.val < c2.val ∧ c2.val < c3.val then 2 else 0)) =
           2 * sumFin (fun c2 : Fin n => sumFin (fun c3 : Fin n =>
             if c1.val < c2.val ∧ c2.val < c3.val then 1 else 0)) := by
      intro c1
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro c2
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro c3; split <;> simp
    rw [sumFin_congr this, sumFin_mul_left]
  rw [h2] at hle
  omega

/-! ## Master Elementary Upper-Bound Step Rules (Ready for Kernel Certification!) -/

/-- Rule 1 (KST for `K_{2,2}`): if `2 * q * (U + 1) > n * (n - 1) + m * q * (q + 1)`, then `Z22UB m n U`. -/
theorem z22UB_of_kst_rows {m n U q : Nat}
    (h : n * (n - 1) + m * (q * (q + 1)) < 2 * q * (U + 1)) : Z22UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hj := sumFin_quad_jensen (rdeg A) q
  rw [← countOnes_eq_sum_rdeg] at hj
  have hk := kst_k22_rows hf
  have hm : 2 * q * (U + 1) ≤ 2 * q * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 2 (Deletion for `K_{2,2}`): if `Z22UB (m - 1) n U'` and `m * U' < (m - 1) * (U + 1)`, then `Z22UB m n U`. -/
theorem z22UB_of_del_row {m n U U' : Nat} (hm : 1 ≤ m)
    (hprev : Z22UB (m - 1) n U') (harith : m * U' < (m - 1) * (U + 1)) : Z22UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  obtain ⟨r0, hr0⟩ := exists_le_avg (by omega : 0 < m) (rdeg A)
  rw [← countOnes_eq_sum_rdeg] at hr0
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun _ : Fin n => true
  have hcp_r : countP pr = m - 1 := countP_ne r0
  have hcp_c : countP pc = n := by exact countP_true _
  let B : BinMatrix (m - 1) n := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK22Free B := by
    have hsub := isK22Free_submatrix hf pr pc
    intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                hr, hc, h11, h12, h21, h22⟩
  have hBcnt : countOnes B = countOnes A - rdeg A r0 := by
    have heq : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f : Fin a → Nat) (g : Fin b → Nat),
          (∀ x h1 h2, f ⟨x, h1⟩ = g ⟨x, h2⟩) → sumFin f = sumFin g := by
        intro a b heq f g hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm
      intro r hr1 hr2
      apply hcast hcp_c.symm
      intro c hc1 hc2; rfl
    rw [heq, countOnes_submatrix]
    have hsp := countOnes_split_row A r0
    have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                countOnes (submatrix A pr (fun c => A r0 c)) + countOnes (submatrix A pr (fun c => !(A r0 c))) := by
      rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
      apply sumFin_congr; intro r
      by_cases hne : r.val ≠ r0.val
      · simp only [pr, pc, hne, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [← sumFin_add]
        apply sumFin_congr; intro c; cases A r0 c <;> simp
      · simp [pr, hne]
    dsimp only [pr, pc] at hsum; rw [hsum]; omega
  have hBub : countOnes B ≤ U' := hprev B hBfree
  have hle : countOnes A - rdeg A r0 ≤ U' := by omega
  have hrle : rdeg A r0 ≤ countOnes A := by
    have hsp := countOnes_split_row A r0; omega
  have hmul : (m - 1) * countOnes A ≤ m * U' := by
    have h1 : m * (countOnes A - rdeg A r0) ≤ m * U' := Nat.mul_le_mul_left m hle
    have h2 : m * (countOnes A - rdeg A r0) + m * rdeg A r0 = m * countOnes A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hrle]
    have h3 : (m - 1) * countOnes A + countOnes A = m * countOnes A := by
      calc (m - 1) * countOnes A + countOnes A
          = (m - 1 + 1) * countOnes A := by rw [Nat.add_mul, Nat.one_mul]
        _ = m * countOnes A := by rw [Nat.sub_add_cancel hm]
    omega
  have hge2 : (m - 1) * (U + 1) ≤ (m - 1) * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 3 (Max-degree Split for `K_{2,2}`): if every `d` with `U + 1 ≤ m * d` and `d ≤ n` satisfies
`d + (m - 1) + f(n - d) ≤ U` where `Z22UB (m - 1) (n - d) (f (n - d))`, then `Z22UB m n U`. -/
theorem z22UB_of_split_row {m n U : Nat} (hm : 1 ≤ m) (f : Nat → Nat)
    (hf_ub : ∀ k ≤ n, Z22UB (m - 1) k (f k))
    (hcheck : ∀ d ≤ n, U + 1 ≤ m * d → d + (m - 1) + f (n - d) ≤ U) :
    Z22UB m n U := by
  intro A hfree
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  obtain ⟨r0, hr0⟩ := exists_ge_avg (by omega : 0 < m) (rdeg A)
  rw [← countOnes_eq_sum_rdeg] at hr0
  have hd_le : rdeg A r0 ≤ n := rdeg_le A r0
  have hd_ge : U + 1 ≤ m * rdeg A r0 := by omega
  have hsp := countOnes_split_row A r0
  have h1 := k22_row_neighborhood_le hfree r0
  -- Bound the complement submatrix by f (n - rdeg A r0)
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun c : Fin n => !(A r0 c)
  have hcp_r : countP pr = m - 1 := countP_ne r0
  have hcp_c : countP pc = n - rdeg A r0 := by
    have hc := countP_complement (fun c => A r0 c)
    have hd_eq : countP (fun c => A r0 c) = rdeg A r0 := rfl
    dsimp only [pc]
    omega
  let B : BinMatrix (m - 1) (n - rdeg A r0) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK22Free B := by
    have hsub := isK22Free_submatrix hfree pr pc
    intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                hr, hc, h11, h12, h21, h22⟩
  have hBcnt : countOnes B = countOnes (submatrix A pr pc) := by
    unfold countOnes B
    have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
        (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
      intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
    apply hcast hcp_r.symm; intro r _ _
    apply hcast hcp_c.symm; intro c _ _; rfl
  have h2 : countOnes (submatrix A pr pc) ≤ f (n - rdeg A r0) := by
    rw [← hBcnt]; exact hf_ub (n - rdeg A r0) (by omega) B hBfree
  dsimp only [pr, pc] at h2
  have hchk := hcheck (rdeg A r0) hd_le hd_ge
  omega

/-- Rule 4 (KST for `K_{2,3}` rows): cubic Jensen bound. -/
theorem z23UB_of_kst_rows {m n U q : Nat}
    (h : n * (n - 1) * (n - 2) + m * (2 * (q + 1) * q * (q - 1)) < 3 * q * (q - 1) * (U + 1)) :
    Z23UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hj := sumFin_cubic_jensen (rdeg A) q
  rw [← countOnes_eq_sum_rdeg] at hj
  have hk := kst_k23_rows hf
  have hm : 3 * q * (q - 1) * (U + 1) ≤ 3 * q * (q - 1) * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 5 (KST for `K_{2,3}` cols): quadratic Jensen bound. -/
theorem z23UB_of_kst_cols {m n U q : Nat}
    (h : 2 * (m * (m - 1)) + n * (q * (q + 1)) < 2 * q * (U + 1)) :
    Z23UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hj := sumFin_quad_jensen (cdeg A) q
  rw [← countOnes_eq_sum_cdeg] at hj
  have hk := kst_k23_cols hf
  have hm : 2 * q * (U + 1) ≤ 2 * q * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 6 (Deletion for `K_{2,3}`, row & col). -/
theorem z23UB_of_del_row {m n U U' : Nat} (hm : 1 ≤ m)
    (hprev : Z23UB (m - 1) n U') (harith : m * U' < (m - 1) * (U + 1)) : Z23UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  obtain ⟨r0, hr0⟩ := exists_le_avg (by omega : 0 < m) (rdeg A)
  rw [← countOnes_eq_sum_rdeg] at hr0
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun _ : Fin n => true
  have hcp_r : countP pr = m - 1 := countP_ne r0
  have hcp_c : countP pc = n := by exact countP_true _
  let B : BinMatrix (m - 1) n := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK23Free B := by
    have hsub := isK23Free_submatrix hf pr pc
    intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  have hBcnt : countOnes B = countOnes A - rdeg A r0 := by
    have heq : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [heq, countOnes_submatrix]
    have hsp := countOnes_split_row A r0
    have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                countOnes (submatrix A pr (fun c => A r0 c)) + countOnes (submatrix A pr (fun c => !(A r0 c))) := by
      rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
      apply sumFin_congr; intro r
      by_cases hne : r.val ≠ r0.val
      · simp only [pr, pc, hne, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [← sumFin_add]; apply sumFin_congr; intro c; cases A r0 c <;> simp
      · simp [pr, hne]
    dsimp only [pr, pc] at hsum; rw [hsum]; omega
  have hBub : countOnes B ≤ U' := hprev B hBfree
  have hrle : rdeg A r0 ≤ countOnes A := by have hsp := countOnes_split_row A r0; omega
  have hmul : (m - 1) * countOnes A ≤ m * U' := by
    have h1 : m * (countOnes A - rdeg A r0) ≤ m * U' := Nat.mul_le_mul_left m (by omega)
    have h2 : m * (countOnes A - rdeg A r0) + m * rdeg A r0 = m * countOnes A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hrle]
    have h3 : (m - 1) * countOnes A + countOnes A = m * countOnes A := by
      calc (m - 1) * countOnes A + countOnes A
          = (m - 1 + 1) * countOnes A := by rw [Nat.add_mul, Nat.one_mul]
        _ = m * countOnes A := by rw [Nat.sub_add_cancel hm]
    omega
  have hge2 : (m - 1) * (U + 1) ≤ (m - 1) * countOnes A := Nat.mul_le_mul_left _ hge
  omega

theorem z23UB_of_del_col {m n U U' : Nat} (hn : 1 ≤ n)
    (hprev : Z23UB m (n - 1) U') (harith : n * U' < (n - 1) * (U + 1)) : Z23UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  obtain ⟨c0, hc0⟩ := exists_le_avg (by omega : 0 < n) (cdeg A)
  rw [← countOnes_eq_sum_cdeg] at hc0
  let pr := fun _ : Fin m => true
  let pc := fun c : Fin n => decide (c.val ≠ c0.val)
  have hcp_r : countP pr = m := by exact countP_true _
  have hcp_c : countP pc = n - 1 := countP_ne c0
  let B : BinMatrix m (n - 1) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK23Free B := by
    have hsub := isK23Free_submatrix hf pr pc
    intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  have hBcnt : countOnes B = countOnes A - cdeg A c0 := by
    have heq : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [heq, countOnes_submatrix]
    have hsp := countOnes_split_col A c0
    have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                countOnes (submatrix A (fun r => A r c0) pc) + countOnes (submatrix A (fun r => !(A r c0)) pc) := by
      rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
      apply sumFin_congr; intro r
      cases A r c0 <;> simp [pr]
    dsimp only [pr, pc] at hsum; rw [hsum]; omega
  have hBub : countOnes B ≤ U' := hprev B hBfree
  have hcle : cdeg A c0 ≤ countOnes A := by have hsp := countOnes_split_col A c0; omega
  have hmul : (n - 1) * countOnes A ≤ n * U' := by
    have h1 : n * (countOnes A - cdeg A c0) ≤ n * U' := Nat.mul_le_mul_left n (by omega)
    have h2 : n * (countOnes A - cdeg A c0) + n * cdeg A c0 = n * countOnes A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcle]
    have h3 : (n - 1) * countOnes A + countOnes A = n * countOnes A := by
      calc (n - 1) * countOnes A + countOnes A
          = (n - 1 + 1) * countOnes A := by rw [Nat.add_mul, Nat.one_mul]
        _ = n * countOnes A := by rw [Nat.sub_add_cancel hn]
    omega
  have hge2 : (n - 1) * (U + 1) ≤ (n - 1) * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 7 (Roman Sum with Affine Certificate for `K_{2,3}` via `K_{2,2}`):
For `E = U + 1` (actually any `E ≥ U + 1`), if every column degree `e` obeys `den * f22(e) ≤ num * e + beta`
(where `Z22UB e (n - 1) (f22 e)`), and `den * (2 * q * E - m * q * (q + 1)) > num * E + n * beta`
with `2 * q * den ≥ num` (so the contradiction holds for ALL `E ≥ U + 1`!), then `Z23UB m n U`! -/
theorem z23UB_of_roman_col {m n U q den num beta : Nat}
    (f22 : Nat → Nat)
    (hf22 : ∀ e ≤ m, Z22UB e (n - 1) (f22 e))
    (haff : ∀ e ≤ m, den * f22 e ≤ num * e + beta)
    (hslope : num ≤ 2 * q * den)
    (hrefute : num * (U + 1) + n * beta + den * (m * (q * (q + 1))) < den * (2 * q * (U + 1))) :
    Z23UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  -- 1. Lower bound on sum_r rdeg r * (rdeg r - 1) via quad Jensen
  have hj := sumFin_quad_jensen (rdeg A) q
  rw [← countOnes_eq_sum_rdeg] at hj
  -- 2. Upper bound on sum_r rdeg r * (rdeg r - 1) via Roman sum over columns
  have hrom : sumFin (fun r : Fin m => rdeg A r * (rdeg A r - 1)) ≤
              sumFin (fun c : Fin n => f22 (cdeg A c)) := by
    rw [← roman_col_sum_eq A]
    apply sumFin_le_sumFin; intro c0
    rw [← countOnes_col_neighborhood_eq A c0]
    let pr := fun r : Fin m => A r c0
    let pc := fun c : Fin n => decide (c.val ≠ c0.val)
    have hcp_r : countP pr = cdeg A c0 := rfl
    have hcp_c : countP pc = n - 1 := countP_ne c0
    let B : BinMatrix (cdeg A c0) (n - 1) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK22Free B := by
      have hsub := isK22Free_col_neighborhood hf c0
      intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                  hr, hc, h11, h12, h21, h22⟩
    have hBcnt : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [← hBcnt]
    exact hf22 (cdeg A c0) (cdeg_le A c0) B hBfree
  -- 3. Affine upper bound on den * sum_c f22 (cdeg A c)
  have hlin : den * sumFin (fun c : Fin n => f22 (cdeg A c)) ≤ num * countOnes A + n * beta := by
    rw [← sumFin_mul_left]
    calc sumFin (fun c : Fin n => den * f22 (cdeg A c))
        ≤ sumFin (fun c : Fin n => num * cdeg A c + beta) :=
          sumFin_le_sumFin (fun c => haff (cdeg A c) (cdeg_le A c))
      _ = sumFin (fun c : Fin n => num * cdeg A c) + sumFin (fun _ : Fin n => beta) := sumFin_add _ _
      _ = num * countOnes A + n * beta := by
          rw [sumFin_mul_left, ← countOnes_eq_sum_cdeg, sumFin_const]
  -- 4. Combine: den * (2 * q * E) ≤ num * E + n * beta + den * (m * q * (q + 1))
  have h1 : den * (2 * q * countOnes A) ≤ den * (sumFin (fun r => rdeg A r * (rdeg A r - 1)) + m * (q * (q + 1))) :=
    Nat.mul_le_mul_left den hj
  have h2 : den * sumFin (fun r => rdeg A r * (rdeg A r - 1)) ≤ den * sumFin (fun c => f22 (cdeg A c)) :=
    Nat.mul_le_mul_left den hrom
  rw [Nat.mul_add] at h1
  -- Monotonicity from E ≥ U + 1 using num ≤ 2 * q * den
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  have hmon : num * d ≤ den * (2 * q * d) := by
    have : den * (2 * q * d) = (2 * q * den) * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm den (2 * q)]
    rw [this]; exact Nat.mul_le_mul_right d hslope
  have hE1 : den * (2 * q * countOnes A) = den * (2 * q * (U + 1)) + den * (2 * q * d) := by
    rw [hd, Nat.mul_add, Nat.mul_add]
  have hE2 : num * countOnes A = num * (U + 1) + num * d := by
    rw [hd, Nat.mul_add]
  omega


/-- Rule 8 (KST for `K_{3,3}` rows): cubic Jensen bound. -/
theorem z33UB_of_kst_rows {m n U q : Nat}
    (h : 2 * (n * (n - 1) * (n - 2)) + m * (2 * (q + 1) * q * (q - 1)) < 3 * q * (q - 1) * (U + 1)) :
    ZarankiewiczUpperBound m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hj := sumFin_cubic_jensen (rdeg A) q
  rw [← countOnes_eq_sum_rdeg] at hj
  have hk := kst_k33_rows hf
  have hm : 3 * q * (q - 1) * (U + 1) ≤ 3 * q * (q - 1) * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 9 (Deletion for `K_{3,3}` row): `Z33UB (m - 1) n U' → m * U' < (m - 1) * (U + 1) → Z33UB m n U`. -/
theorem z33UB_of_del_row {m n U U' : Nat} (hm : 1 ≤ m)
    (hprev : ZarankiewiczUpperBound (m - 1) n U') (harith : m * U' < (m - 1) * (U + 1)) :
    ZarankiewiczUpperBound m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  obtain ⟨r0, hr0⟩ := exists_le_avg (by omega : 0 < m) (rdeg A)
  rw [← countOnes_eq_sum_rdeg] at hr0
  let pr := fun r : Fin m => decide (r.val ≠ r0.val)
  let pc := fun _ : Fin n => true
  have hcp_r : countP pr = m - 1 := countP_ne r0
  have hcp_c : countP pc = n := by exact countP_true _
  let B : BinMatrix (m - 1) n := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hBfree : IsK33Free B := by
    have hsub := isK33Free_submatrix hf pr pc
    intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
           h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨r3.val, hcp_r.symm ▸ r3.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                hr12, hr23, hc12, hc23, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  have hBcnt : countOnes B = countOnes A - rdeg A r0 := by
    have heq : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [heq, countOnes_submatrix]
    have hsp := countOnes_split_row A r0
    have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                countOnes (submatrix A pr (fun c => A r0 c)) + countOnes (submatrix A pr (fun c => !(A r0 c))) := by
      rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
      apply sumFin_congr; intro r
      by_cases hne : r.val ≠ r0.val
      · simp only [pr, pc, hne, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [← sumFin_add]; apply sumFin_congr; intro c; cases A r0 c <;> simp
      · simp [pr, hne]
    dsimp only [pr, pc] at hsum; rw [hsum]; omega
  have hBub : countOnes B ≤ U' := hprev B hBfree
  have hrle : rdeg A r0 ≤ countOnes A := by have hsp := countOnes_split_row A r0; omega
  have hmul : (m - 1) * countOnes A ≤ m * U' := by
    have h1 : m * (countOnes A - rdeg A r0) ≤ m * U' := Nat.mul_le_mul_left m (by omega)
    have h2 : m * (countOnes A - rdeg A r0) + m * rdeg A r0 = m * countOnes A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hrle]
    have h3 : (m - 1) * countOnes A + countOnes A = m * countOnes A := by
      calc (m - 1) * countOnes A + countOnes A
          = (m - 1 + 1) * countOnes A := by rw [Nat.add_mul, Nat.one_mul]
        _ = m * countOnes A := by rw [Nat.sub_add_cancel hm]
    omega
  have hge2 : (m - 1) * (U + 1) ≤ (m - 1) * countOnes A := Nat.mul_le_mul_left _ hge
  omega

/-- Rule 10 (Roman Sum with Affine Certificate for `K_{3,3}` via `K_{2,3}`):
If `Z23UB (m - 1) d (f23 d)` for all `d ≤ n`, and `den * f23 d ≤ num * d + beta` for all `d ≤ n`
(or even better: for all `d` that are valid row degrees!), and `num ≤ 2 * q * den`, and
`num * (U + 1) + m * beta + den * (n * q * (q + 1)) < den * (2 * q * (U + 1))`, then `Z33UB m n U`! -/
theorem z33UB_of_roman_row {m n U q den num beta : Nat}
    (f23 : Nat → Nat)
    (hf23 : ∀ d ≤ n, Z23UB (m - 1) d (f23 d))
    (haff : ∀ d ≤ n, den * f23 d ≤ num * d + beta)
    (hslope : num ≤ 2 * q * den)
    (hrefute : num * (U + 1) + m * beta + den * (n * (q * (q + 1))) < den * (2 * q * (U + 1))) :
    ZarankiewiczUpperBound m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hj := sumFin_quad_jensen (cdeg A) q
  rw [← countOnes_eq_sum_cdeg] at hj
  have hrom : sumFin (fun c : Fin n => cdeg A c * (cdeg A c - 1)) ≤
              sumFin (fun r : Fin m => f23 (rdeg A r)) := by
    rw [← roman_row_sum_eq A]
    apply sumFin_le_sumFin; intro r0
    rw [← countOnes_row_neighborhood_eq A r0]
    let pr := fun r : Fin m => decide (r.val ≠ r0.val)
    let pc := fun c : Fin n => A r0 c
    have hcp_r : countP pr = m - 1 := countP_ne r0
    have hcp_c : countP pc = rdeg A r0 := rfl
    let B : BinMatrix (m - 1) (rdeg A r0) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK23Free B := by
      have hsub := isK23Free_row_neighborhood hf r0
      intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                  ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                  hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    have hBcnt : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [← hBcnt]
    exact hf23 (rdeg A r0) (rdeg_le A r0) B hBfree
  have hlin : den * sumFin (fun r : Fin m => f23 (rdeg A r)) ≤ num * countOnes A + m * beta := by
    rw [← sumFin_mul_left]
    calc sumFin (fun r : Fin m => den * f23 (rdeg A r))
        ≤ sumFin (fun r : Fin m => num * rdeg A r + beta) :=
          sumFin_le_sumFin (fun r => haff (rdeg A r) (rdeg_le A r))
      _ = sumFin (fun r : Fin m => num * rdeg A r) + sumFin (fun _ : Fin m => beta) := sumFin_add _ _
      _ = num * countOnes A + m * beta := by
          rw [sumFin_mul_left, ← countOnes_eq_sum_rdeg, sumFin_const]
  have h1 : den * (2 * q * countOnes A) ≤ den * (sumFin (fun c => cdeg A c * (cdeg A c - 1)) + n * (q * (q + 1))) :=
    Nat.mul_le_mul_left den hj
  have h2 : den * sumFin (fun c => cdeg A c * (cdeg A c - 1)) ≤ den * sumFin (fun r => f23 (rdeg A r)) :=
    Nat.mul_le_mul_left den hrom
  rw [Nat.mul_add] at h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  have hmon : num * d ≤ den * (2 * q * d) := by
    have : den * (2 * q * d) = (2 * q * den) * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm den (2 * q)]
    rw [this]; exact Nat.mul_le_mul_right d hslope
  have hE1 : den * (2 * q * countOnes A) = den * (2 * q * (U + 1)) + den * (2 * q * d) := by
    rw [hd, Nat.mul_add, Nat.mul_add]
  have hE2 : num * countOnes A = num * (U + 1) + num * d := by
    rw [hd, Nat.mul_add]
  omega


/-- Rule 10b (Filtered Roman Sum for `K_{3,3}`): only checks affine bound on `d ≥ dmin`
where `dmin = (U + 1) - U_del` (since deleting any row of degree `d` leaves `≥ (U+1) - d` ones!). -/
theorem z33UB_of_roman_row_filtered {m n U U_del q den num beta : Nat}
    (hdel : ZarankiewiczUpperBound (m - 1) n U_del)
    (f23 : Nat → Nat)
    (hf23 : ∀ d ≤ n, Z23UB (m - 1) d (f23 d))
    (haff : ∀ d ≤ n, U + 1 ≤ U_del + d → den * f23 d ≤ num * d + beta)
    (hslope : num ≤ 2 * q * den)
    (hrefute : num * (U + 1) + m * beta + den * (n * (q * (q + 1))) < den * (2 * q * (U + 1))) :
    ZarankiewiczUpperBound m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  -- Every row r0 satisfies U + 1 ≤ U_del + rdeg A r0!
  have hrmin : ∀ r0 : Fin m, U + 1 ≤ U_del + rdeg A r0 := by
    intro r0
    let pr := fun r : Fin m => decide (r.val ≠ r0.val)
    let pc := fun _ : Fin n => true
    have hcp_r : countP pr = m - 1 := countP_ne r0
    have hcp_c : countP pc = n := by exact countP_true _
    let B : BinMatrix (m - 1) n := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK33Free B := by
      have hsub := isK33Free_submatrix hf pr pc
      intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
             h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨r3.val, hcp_r.symm ▸ r3.isLt⟩,
                  ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                  hr12, hr23, hc12, hc23, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    have hBcnt : countOnes B = countOnes A - rdeg A r0 := by
      have heq : countOnes B = countOnes (submatrix A pr pc) := by
        unfold countOnes B
        have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
            (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
          intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
        apply hcast hcp_r.symm; intro r _ _
        apply hcast hcp_c.symm; intro c _ _; rfl
      rw [heq, countOnes_submatrix]
      have hsp := countOnes_split_row A r0
      have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                  countOnes (submatrix A pr (fun c => A r0 c)) + countOnes (submatrix A pr (fun c => !(A r0 c))) := by
        rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
        apply sumFin_congr; intro r
        by_cases hne : r.val ≠ r0.val
        · simp only [pr, pc, hne, ne_eq, not_false_eq_true, decide_true, ite_true]
          rw [← sumFin_add]; apply sumFin_congr; intro c; cases A r0 c <;> simp
        · simp [pr, hne]
      dsimp only [pr, pc] at hsum; rw [hsum]; omega
    have hBub := hdel B hBfree
    omega
  have hj := sumFin_quad_jensen (cdeg A) q
  rw [← countOnes_eq_sum_cdeg] at hj
  have hrom : sumFin (fun c : Fin n => cdeg A c * (cdeg A c - 1)) ≤
              sumFin (fun r : Fin m => f23 (rdeg A r)) := by
    rw [← roman_row_sum_eq A]
    apply sumFin_le_sumFin; intro r0
    rw [← countOnes_row_neighborhood_eq A r0]
    let pr := fun r : Fin m => decide (r.val ≠ r0.val)
    let pc := fun c : Fin n => A r0 c
    have hcp_r : countP pr = m - 1 := countP_ne r0
    have hcp_c : countP pc = rdeg A r0 := rfl
    let B : BinMatrix (m - 1) (rdeg A r0) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK23Free B := by
      have hsub := isK23Free_row_neighborhood hf r0
      intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                  ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                  hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    have hBcnt : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [← hBcnt]
    exact hf23 (rdeg A r0) (rdeg_le A r0) B hBfree
  have hlin : den * sumFin (fun r : Fin m => f23 (rdeg A r)) ≤ num * countOnes A + m * beta := by
    rw [← sumFin_mul_left]
    calc sumFin (fun r : Fin m => den * f23 (rdeg A r))
        ≤ sumFin (fun r : Fin m => num * rdeg A r + beta) :=
          sumFin_le_sumFin (fun r => haff (rdeg A r) (rdeg_le A r) (hrmin r))
      _ = sumFin (fun r : Fin m => num * rdeg A r) + sumFin (fun _ : Fin m => beta) := sumFin_add _ _
      _ = num * countOnes A + m * beta := by
          rw [sumFin_mul_left, ← countOnes_eq_sum_rdeg, sumFin_const]
  have h1 : den * (2 * q * countOnes A) ≤ den * (sumFin (fun c => cdeg A c * (cdeg A c - 1)) + n * (q * (q + 1))) :=
    Nat.mul_le_mul_left den hj
  have h2 : den * sumFin (fun c => cdeg A c * (cdeg A c - 1)) ≤ den * sumFin (fun r => f23 (rdeg A r)) :=
    Nat.mul_le_mul_left den hrom
  rw [Nat.mul_add] at h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  have hmon : num * d ≤ den * (2 * q * d) := by
    have : den * (2 * q * d) = (2 * q * den) * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm den (2 * q)]
    rw [this]; exact Nat.mul_le_mul_right d hslope
  have hE1 : den * (2 * q * countOnes A) = den * (2 * q * (U + 1)) + den * (2 * q * d) := by
    rw [hd, Nat.mul_add, Nat.mul_add]
  have hE2 : num * countOnes A = num * (U + 1) + num * d := by
    rw [hd, Nat.mul_add]
  omega

/-- Rule 10c (Two-Sided Split-Filtered Roman Sum for `K_{3,3}`): filters row degrees `d`
both from below (`U + 1 ≤ U_del + d`) and via the Culik–Guy–Roman row split
(`U + 1 ≤ d + f23 d + f33 (n - d)`). -/
theorem z33UB_of_roman_row_split_filtered {m n U U_del q den num beta : Nat}
    (hdel : ZarankiewiczUpperBound (m - 1) n U_del)
    (f23 : Nat → Nat)
    (hf23 : ∀ d ≤ n, Z23UB (m - 1) d (f23 d))
    (f33 : Nat → Nat)
    (hf33 : ∀ k ≤ n, ZarankiewiczUpperBound (m - 1) k (f33 k))
    (haff : ∀ d ≤ n, U + 1 ≤ U_del + d → U + 1 ≤ d + f23 d + f33 (n - d) → den * f23 d ≤ num * d + beta)
    (hslope : num ≤ 2 * q * den)
    (hrefute : num * (U + 1) + m * beta + den * (n * (q * (q + 1))) < den * (2 * q * (U + 1))) :
    ZarankiewiczUpperBound m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
      (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
    intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
  -- Helper: row neighborhood bound `countOnes (submatrix A (r ≠ r0) (A r0)) ≤ f23 (rdeg A r0)`
  have hrow_nb : ∀ r0 : Fin m,
      countOnes (submatrix A (fun r : Fin m => decide (r.val ≠ r0.val)) (fun c : Fin n => A r0 c)) ≤ f23 (rdeg A r0) := by
    intro r0
    let pr := fun r : Fin m => decide (r.val ≠ r0.val)
    let pc := fun c : Fin n => A r0 c
    have hcp_r : countP pr = m - 1 := countP_ne r0
    have hcp_c : countP pc = rdeg A r0 := rfl
    let B : BinMatrix (m - 1) (rdeg A r0) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK23Free B := by
      have hsub := isK23Free_row_neighborhood hf r0
      intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                  ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                  hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    have hBcnt : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [← hBcnt]
    exact hf23 (rdeg A r0) (rdeg_le A r0) B hBfree
  -- Every row r0 satisfies U + 1 ≤ U_del + rdeg A r0 and U + 1 ≤ rdeg A r0 + f23 (rdeg A r0) + f33 (n - rdeg A r0)
  have hrmin : ∀ r0 : Fin m, U + 1 ≤ U_del + rdeg A r0 := by
    intro r0
    let pr := fun r : Fin m => decide (r.val ≠ r0.val)
    let pc := fun _ : Fin n => true
    have hcp_r : countP pr = m - 1 := countP_ne r0
    have hcp_c : countP pc = n := countP_true _
    let B : BinMatrix (m - 1) n := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK33Free B := by
      have hsub := isK33Free_submatrix hf pr pc
      intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
             h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨r3.val, hcp_r.symm ▸ r3.isLt⟩,
                  ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                  hr12, hr23, hc12, hc23, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    have hBcnt : countOnes B = countOnes A - rdeg A r0 := by
      have heq : countOnes B = countOnes (submatrix A pr pc) := by
        unfold countOnes B
        apply hcast hcp_r.symm; intro r _ _
        apply hcast hcp_c.symm; intro c _ _; rfl
      rw [heq, countOnes_submatrix]
      have hsp := countOnes_split_row A r0
      have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                  countOnes (submatrix A pr (fun c => A r0 c)) + countOnes (submatrix A pr (fun c => !(A r0 c))) := by
        rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
        apply sumFin_congr; intro r
        by_cases hne : r.val ≠ r0.val
        · simp only [pr, pc, hne, ne_eq, not_false_eq_true, decide_true, ite_true]
          rw [← sumFin_add]; apply sumFin_congr; intro c; cases A r0 c <;> simp
        · simp [pr, hne]
      dsimp only [pr, pc] at hsum; rw [hsum]; omega
    have hBub := hdel B hBfree
    omega
  have hrsplit : ∀ r0 : Fin m, U + 1 ≤ rdeg A r0 + f23 (rdeg A r0) + f33 (n - rdeg A r0) := by
    intro r0
    have hsp := countOnes_split_row A r0
    have h1 := hrow_nb r0
    let pr := fun r : Fin m => decide (r.val ≠ r0.val)
    let pc2 := fun c : Fin n => !(A r0 c)
    have hcp_r : countP pr = m - 1 := countP_ne r0
    have hcp_c2 : countP pc2 = n - rdeg A r0 := by
      have hc := countP_complement (fun c => A r0 c)
      have hd_eq : countP (fun c => A r0 c) = rdeg A r0 := rfl
      dsimp only [pc2]; omega
    let B2 : BinMatrix (m - 1) (n - rdeg A r0) :=
      fun r c => submatrix A pr pc2 ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c2.symm ▸ c.isLt⟩
    have hB2free : IsK33Free B2 := by
      have hsub := isK33Free_submatrix hf pr pc2
      intro ⟨r1, r2, r3, c1, c2, c3, hr12, hr23, hc12, hc23,
             h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨r3.val, hcp_r.symm ▸ r3.isLt⟩,
                  ⟨c1.val, hcp_c2.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c2.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c2.symm ▸ c3.isLt⟩,
                  hr12, hr23, hc12, hc23, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    have hB2cnt : countOnes B2 = countOnes (submatrix A pr pc2) := by
      unfold countOnes B2
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c2.symm; intro c _ _; rfl
    have h2 : countOnes (submatrix A pr pc2) ≤ f33 (n - rdeg A r0) := by
      rw [← hB2cnt]; exact hf33 (n - rdeg A r0) (by have := rdeg_le A r0; omega) B2 hB2free
    dsimp only [pr, pc2] at h2
    omega
  have hj := sumFin_quad_jensen (cdeg A) q
  rw [← countOnes_eq_sum_cdeg] at hj
  have hrom : sumFin (fun c : Fin n => cdeg A c * (cdeg A c - 1)) ≤
              sumFin (fun r : Fin m => f23 (rdeg A r)) := by
    rw [← roman_row_sum_eq A]
    apply sumFin_le_sumFin; intro r0
    rw [← countOnes_row_neighborhood_eq A r0]
    exact hrow_nb r0
  have hlin : den * sumFin (fun r : Fin m => f23 (rdeg A r)) ≤ num * countOnes A + m * beta := by
    rw [← sumFin_mul_left]
    calc sumFin (fun r : Fin m => den * f23 (rdeg A r))
        ≤ sumFin (fun r : Fin m => num * rdeg A r + beta) :=
          sumFin_le_sumFin (fun r => haff (rdeg A r) (rdeg_le A r) (hrmin r) (hrsplit r))
      _ = sumFin (fun r : Fin m => num * rdeg A r) + sumFin (fun _ : Fin m => beta) := sumFin_add _ _
      _ = num * countOnes A + m * beta := by
          rw [sumFin_mul_left, ← countOnes_eq_sum_rdeg, sumFin_const]
  have h1 : den * (2 * q * countOnes A) ≤ den * (sumFin (fun c => cdeg A c * (cdeg A c - 1)) + n * (q * (q + 1))) :=
    Nat.mul_le_mul_left den hj
  have h2 : den * sumFin (fun c => cdeg A c * (cdeg A c - 1)) ≤ den * sumFin (fun r => f23 (rdeg A r)) :=
    Nat.mul_le_mul_left den hrom
  rw [Nat.mul_add] at h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  have hmon : num * d ≤ den * (2 * q * d) := by
    have : den * (2 * q * d) = (2 * q * den) * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm den (2 * q)]
    rw [this]; exact Nat.mul_le_mul_right d hslope
  have hE1 : den * (2 * q * countOnes A) = den * (2 * q * (U + 1)) + den * (2 * q * d) := by
    rw [hd, Nat.mul_add, Nat.mul_add]
  have hE2 : num * countOnes A = num * (U + 1) + num * d := by
    rw [hd, Nat.mul_add]
  omega

/-- Rule 6b (Max-degree Column Split for `K_{2,3}` via `K_{2,2}`):
If every `e ≤ m` with `U + 1 ≤ n * e` satisfies `e + f22 e + f23 (m - e) ≤ U`, then `Z23UB m n U`. -/
theorem z23UB_of_split_col {m n U : Nat} (hn : 1 ≤ n)
    (f22 : Nat → Nat) (f23 : Nat → Nat)
    (hf22 : ∀ e ≤ m, Z22UB e (n - 1) (f22 e))
    (hf23 : ∀ k ≤ m, Z23UB k (n - 1) (f23 k))
    (hcheck : ∀ e ≤ m, U + 1 ≤ n * e → e + f22 e + f23 (m - e) ≤ U) :
    Z23UB m n U := by
  intro A hfree
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  obtain ⟨c0, hc0⟩ := exists_ge_avg (by omega : 0 < n) (cdeg A)
  rw [← countOnes_eq_sum_cdeg] at hc0
  have he_le : cdeg A c0 ≤ m := cdeg_le A c0
  have he_ge : U + 1 ≤ n * cdeg A c0 := by omega
  have hsp := countOnes_split_col A c0
  -- 1. Neighborhood on rows where A r c0 = true is K_{2,2}-free of size (cdeg A c0) × (n - 1)
  let pr1 := fun r : Fin m => A r c0
  let pc := fun c : Fin n => decide (c.val ≠ c0.val)
  have hcp_r1 : countP pr1 = cdeg A c0 := rfl
  have hcp_c : countP pc = n - 1 := countP_ne c0
  let B1 : BinMatrix (cdeg A c0) (n - 1) :=
    fun r c => submatrix A pr1 pc ⟨r.val, hcp_r1.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hB1free : IsK22Free B1 := by
    have hsub := isK22Free_col_neighborhood hfree c0
    intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
    exact hsub ⟨⟨r1.val, hcp_r1.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r1.symm ▸ r2.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                hr, hc, h11, h12, h21, h22⟩
  have hB1cnt : countOnes B1 = countOnes (submatrix A pr1 pc) := by
    unfold countOnes B1
    have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
        (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
      intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
    apply hcast hcp_r1.symm; intro r _ _
    apply hcast hcp_c.symm; intro c _ _; rfl
  have h1 : countOnes (submatrix A pr1 pc) ≤ f22 (cdeg A c0) := by
    rw [← hB1cnt]; exact hf22 (cdeg A c0) he_le B1 hB1free
  -- 2. Complement on rows where A r c0 = false is K_{2,3}-free of size (m - cdeg A c0) × (n - 1)
  let pr2 := fun r : Fin m => !(A r c0)
  have hcp_r2 : countP pr2 = m - cdeg A c0 := by
    have hc := countP_complement (fun r => A r c0)
    have hd_eq : countP (fun r => A r c0) = cdeg A c0 := rfl
    dsimp only [pr2]; omega
  let B2 : BinMatrix (m - cdeg A c0) (n - 1) :=
    fun r c => submatrix A pr2 pc ⟨r.val, hcp_r2.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
  have hB2free : IsK23Free B2 := by
    have hsub := isK23Free_submatrix hfree pr2 pc
    intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    exact hsub ⟨⟨r1.val, hcp_r2.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r2.symm ▸ r2.isLt⟩,
                ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
  have hB2cnt : countOnes B2 = countOnes (submatrix A pr2 pc) := by
    unfold countOnes B2
    have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
        (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
      intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
    apply hcast hcp_r2.symm; intro r _ _
    apply hcast hcp_c.symm; intro c _ _; rfl
  have h2 : countOnes (submatrix A pr2 pc) ≤ f23 (m - cdeg A c0) := by
    rw [← hB2cnt]; exact hf23 (m - cdeg A c0) (by omega) B2 hB2free
  dsimp only [pr1, pr2, pc] at h1 h2
  have hchk := hcheck (cdeg A c0) he_le he_ge
  omega

/-- Rule 7b (Filtered Roman Sum for `K_{2,3}` via `K_{2,2}`): filters column degrees `e` by `U + 1 ≤ U_del + e`. -/
theorem z23UB_of_roman_col_filtered {m n U U_del q den num beta : Nat}
    (hdel : Z23UB m (n - 1) U_del)
    (f22 : Nat → Nat)
    (hf22 : ∀ e ≤ m, Z22UB e (n - 1) (f22 e))
    (haff : ∀ e ≤ m, U + 1 ≤ U_del + e → den * f22 e ≤ num * e + beta)
    (hslope : num ≤ 2 * q * den)
    (hrefute : num * (U + 1) + n * beta + den * (m * (q * (q + 1))) < den * (2 * q * (U + 1))) :
    Z23UB m n U := by
  intro A hf
  apply Nat.le_of_not_lt; intro hgt
  have hge : U + 1 ≤ countOnes A := by omega
  have hcmin : ∀ c0 : Fin n, U + 1 ≤ U_del + cdeg A c0 := by
    intro c0
    let pr := fun _ : Fin m => true
    let pc := fun c : Fin n => decide (c.val ≠ c0.val)
    have hcp_r : countP pr = m := by exact countP_true _
    have hcp_c : countP pc = n - 1 := countP_ne c0
    let B : BinMatrix m (n - 1) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK23Free B := by
      have hsub := isK23Free_submatrix hf pr pc
      intro ⟨r1, r2, c1, c2, c3, hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩,
                  ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩, ⟨c3.val, hcp_c.symm ▸ c3.isLt⟩,
                  hr, hc12, hc23, h11, h12, h13, h21, h22, h23⟩
    have hBcnt : countOnes B = countOnes A - cdeg A c0 := by
      have heq : countOnes B = countOnes (submatrix A pr pc) := by
        unfold countOnes B
        have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
            (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
          intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
        apply hcast hcp_r.symm; intro r _ _
        apply hcast hcp_c.symm; intro c _ _; rfl
      rw [heq, countOnes_submatrix]
      have hsp := countOnes_split_col A c0
      have hsum : sumFin (fun r : Fin m => if pr r then sumFin (fun c : Fin n => if pc c then (if A r c then 1 else 0) else 0) else 0) =
                  countOnes (submatrix A (fun r => A r c0) pc) + countOnes (submatrix A (fun r => !(A r c0)) pc) := by
        rw [countOnes_submatrix, countOnes_submatrix, ← sumFin_add]
        apply sumFin_congr; intro r; cases A r c0 <;> simp [pr]
      dsimp only [pr, pc] at hsum; rw [hsum]; omega
    have hBub := hdel B hBfree
    omega
  have hj := sumFin_quad_jensen (rdeg A) q
  rw [← countOnes_eq_sum_rdeg] at hj
  have hrom : sumFin (fun r : Fin m => rdeg A r * (rdeg A r - 1)) ≤
              sumFin (fun c : Fin n => f22 (cdeg A c)) := by
    rw [← roman_col_sum_eq A]
    apply sumFin_le_sumFin; intro c0
    rw [← countOnes_col_neighborhood_eq A c0]
    let pr := fun r : Fin m => A r c0
    let pc := fun c : Fin n => decide (c.val ≠ c0.val)
    have hcp_r : countP pr = cdeg A c0 := rfl
    have hcp_c : countP pc = n - 1 := countP_ne c0
    let B : BinMatrix (cdeg A c0) (n - 1) := fun r c => submatrix A pr pc ⟨r.val, hcp_r.symm ▸ r.isLt⟩ ⟨c.val, hcp_c.symm ▸ c.isLt⟩
    have hBfree : IsK22Free B := by
      have hsub := isK22Free_col_neighborhood hf c0
      intro ⟨r1, r2, c1, c2, hr, hc, h11, h12, h21, h22⟩
      exact hsub ⟨⟨r1.val, hcp_r.symm ▸ r1.isLt⟩, ⟨r2.val, hcp_r.symm ▸ r2.isLt⟩, ⟨c1.val, hcp_c.symm ▸ c1.isLt⟩, ⟨c2.val, hcp_c.symm ▸ c2.isLt⟩,
                  hr, hc, h11, h12, h21, h22⟩
    have hBcnt : countOnes B = countOnes (submatrix A pr pc) := by
      unfold countOnes B
      have hcast : ∀ {a b : Nat} (heq : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
          (∀ x h1 h2, f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) → sumFin f1 = sumFin f2 := by
        intro a b heq f1 f2 hfg; subst heq; exact sumFin_congr (fun i => hfg i.val i.isLt i.isLt)
      apply hcast hcp_r.symm; intro r _ _
      apply hcast hcp_c.symm; intro c _ _; rfl
    rw [← hBcnt]
    exact hf22 (cdeg A c0) (cdeg_le A c0) B hBfree
  have hlin : den * sumFin (fun c : Fin n => f22 (cdeg A c)) ≤ num * countOnes A + n * beta := by
    rw [← sumFin_mul_left]
    calc sumFin (fun c : Fin n => den * f22 (cdeg A c))
        ≤ sumFin (fun c : Fin n => num * cdeg A c + beta) :=
          sumFin_le_sumFin (fun c => haff (cdeg A c) (cdeg_le A c) (hcmin c))
      _ = sumFin (fun c : Fin n => num * cdeg A c) + sumFin (fun _ : Fin n => beta) := sumFin_add _ _
      _ = num * countOnes A + n * beta := by
          rw [sumFin_mul_left, ← countOnes_eq_sum_cdeg, sumFin_const]
  have h1 : den * (2 * q * countOnes A) ≤ den * (sumFin (fun r => rdeg A r * (rdeg A r - 1)) + m * (q * (q + 1))) :=
    Nat.mul_le_mul_left den hj
  have h2 : den * sumFin (fun r => rdeg A r * (rdeg A r - 1)) ≤ den * sumFin (fun c => f22 (cdeg A c)) :=
    Nat.mul_le_mul_left den hrom
  rw [Nat.mul_add] at h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  have hmon : num * d ≤ den * (2 * q * d) := by
    have : den * (2 * q * d) = (2 * q * den) * d := by
      rw [← Nat.mul_assoc, Nat.mul_comm den (2 * q)]
    rw [this]; exact Nat.mul_le_mul_right d hslope
  have hE1 : den * (2 * q * countOnes A) = den * (2 * q * (U + 1)) + den * (2 * q * d) := by
    rw [hd, Nat.mul_add, Nat.mul_add]
  have hE2 : num * countOnes A = num * (U + 1) + num * d := by
    rw [hd, Nat.mul_add]
  omega


/-! ## Sound Finite-Range Arithmetic Checker for Fast Kernel Certification -/

def checkAllBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p k && checkAllBelow p k

theorem checkAllBelow_sound {p : Nat → Bool} {N : Nat} (h : checkAllBelow p N = true) :
    ∀ k < N, p k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    unfold checkAllBelow at h
    rw [Bool.and_eq_true] at h
    by_cases heq : k = N
    · subst heq; exact h.1
    · exact ih h.2 k (by omega)

/-- Helper to certify `∀ k ≤ N, P k` from `checkAllBelow (fun k => decide (P k)) (N + 1) = true`. -/
theorem forall_le_of_checkAllBelow {N : Nat} {P : Nat → Prop} [∀ k, Decidable (P k)]
    (h : checkAllBelow (fun k => decide (P k)) (N + 1) = true) :
    ∀ k ≤ N, P k := by
  intro k hk
  exact of_decide_eq_true (checkAllBelow_sound h k (by omega))

end Zarankiewicz

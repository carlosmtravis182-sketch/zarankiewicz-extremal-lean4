import ZarankiewiczUpper
import ZarankiewiczZ23Exact
import Z23Certs.Cert_9_12
import Z23Certs.Cert_12_10
import Z23Certs.Cert_13_10
import Z23Certs.Cert_15_11
import Z23Certs.Cert_13_13
import Z23Certs.Cert_14_13

/-!
# Kernel-Verified Upper Bounds for Zarankiewicz Numbers `Z(m, n, 3, 3)`

Auto-generated minimal derivation DAG (436 lemmas) certifying
14 improved upper bounds (-36 edges total)
directly in Lean 4.36.0's trusted kernel (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

namespace Zarankiewicz.UpperCerts

open Zarankiewicz.Z23Certs

theorem ub33_8_20 : ZarankiewiczUpperBound 8 20 85 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub23_8_0 : Z23UB 8 0 0 :=
  z23UB_base

theorem ub23_8_1 : Z23UB 8 1 8 :=
  z23UB_base

theorem ub23_8_2 : Z23UB 8 2 16 :=
  z23UB_base

theorem ub23_8_3 : Z23UB 8 3 17 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_8_4 : Z23UB 8 4 20 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_8_5 : Z23UB 8 5 24 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_5_6 : Z23UB 5 6 18 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_6_6 : Z23UB 6 6 21 :=
  z23UB_of_del_row (by decide) ub23_5_6 (by decide)

theorem ub23_7_6 : Z23UB 7 6 24 :=
  z23UB_of_del_row (by decide) ub23_6_6 (by decide)

theorem ub23_8_6 : Z23UB 8 6 27 :=
  z23UB_of_del_row (by decide) ub23_7_6 (by decide)

theorem ub23_8_7 : Z23UB 8 7 31 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub22_0_7 : Z22UB 0 7 0 :=
  z22UB_base

theorem ub22_1_7 : Z22UB 1 7 7 :=
  z22UB_base

theorem ub22_2_7 : Z22UB 2 7 8 :=
  z22UB_symm (z22UB_of_kst_rows (q := 1) (by decide))

theorem ub22_3_7 : Z22UB 3 7 10 :=
  z22UB_symm (z22UB_of_kst_rows (q := 1) (by decide))

theorem ub22_4_7 : Z22UB 4 7 13 :=
  z22UB_symm (z22UB_of_kst_rows (q := 1) (by decide))

theorem ub22_5_7 : Z22UB 5 7 15 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_6_7 : Z22UB 6 7 18 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_7_7 : Z22UB 7 7 21 :=
  z22UB_of_kst_rows (q := 2) (by decide)

theorem ub22_7_8 : Z22UB 7 8 22 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_8_7 : Z22UB 8 7 22 :=
  z22UB_symm ub22_7_8

theorem ub23_8_8 : Z23UB 8 8 33 :=
  z23UB_of_roman_col_filtered (U_del := 31) (q := 4) (den := 1) (num := 3) (beta := 1)
    ub23_8_7 (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub22_0_7
      | 1, _ => ub22_1_7
      | 2, _ => ub22_2_7
      | 3, _ => ub22_3_7
      | 4, _ => ub22_4_7
      | 5, _ => ub22_5_7
      | 6, _ => ub22_6_7
      | 7, _ => ub22_7_7
      | 8, _ => ub22_8_7
      | _ + 9, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun e => 34 ≤ 31 + e → 1 * (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22] : List Nat).getD k 0) e ≤ 3 * e + 1) rfl)
    (by decide) (by decide)

theorem ub23_5_9 : Z23UB 5 9 23 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub23_6_9 : Z23UB 6 9 27 :=
  z23UB_of_del_row (by decide) ub23_5_9 (by decide)

theorem ub23_7_9 : Z23UB 7 9 31 :=
  z23UB_of_del_row (by decide) ub23_6_9 (by decide)

theorem ub23_8_9 : Z23UB 8 9 35 :=
  z23UB_of_del_row (by decide) ub23_7_9 (by decide)

theorem ub23_8_10 : Z23UB 8 10 38 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_11 : Z23UB 8 11 40 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_12 : Z23UB 8 12 42 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_13 : Z23UB 8 13 44 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_14 : Z23UB 8 14 46 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_15 : Z23UB 8 15 48 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_16 : Z23UB 8 16 50 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_17 : Z23UB 8 17 52 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_18 : Z23UB 8 18 54 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_8_19 : Z23UB 8 19 56 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub23_8_20 : Z23UB 8 20 58 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub33_9_20 : ZarankiewiczUpperBound 9 20 93 :=
  z33UB_of_roman_row_filtered (U_del := 85) (q := 4) (den := 1) (num := 2) (beta := 18)
    ub33_8_20 (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | 9, _ => ub23_8_9
      | 10, _ => ub23_8_10
      | 11, _ => ub23_8_11
      | 12, _ => ub23_8_12
      | 13, _ => ub23_8_13
      | 14, _ => ub23_8_14
      | 15, _ => ub23_8_15
      | 16, _ => ub23_8_16
      | 17, _ => ub23_8_17
      | 18, _ => ub23_8_18
      | 19, _ => ub23_8_19
      | 20, _ => ub23_8_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 94 ≤ 85 + d → 1 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58] : List Nat).getD k 0) d ≤ 2 * d + 18) rfl)
    (by decide) (by decide)

theorem ub23_9_0 : Z23UB 9 0 0 :=
  z23UB_base

theorem ub23_9_1 : Z23UB 9 1 9 :=
  z23UB_base

theorem ub23_9_2 : Z23UB 9 2 18 :=
  z23UB_base

theorem ub23_9_3 : Z23UB 9 3 19 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_9_4 : Z23UB 9 4 22 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_9_5 : Z23UB 9 5 27 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_9_6 : Z23UB 9 6 30 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_9_7 : Z23UB 9 7 34 :=
  z23UB_of_del_row (by decide) ub23_8_7 (by decide)

theorem ub23_9_8 : Z23UB 9 8 37 :=
  z23UB_of_del_row (by decide) ub23_8_8 (by decide)

theorem ub23_9_9 : Z23UB 9 9 39 :=
  z23UB_of_del_row (by decide) ub23_8_9 (by decide)

theorem ub23_9_10 : Z23UB 9 10 42 :=
  z23UB_of_del_row (by decide) ub23_8_10 (by decide)

theorem ub23_9_11 : Z23UB 9 11 45 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_9_12 : Z23UB 9 12 46 :=
  z23_9_12_le_46 ub23_8_12

theorem ub23_9_13 : Z23UB 9 13 49 :=
  z23UB_of_del_row (by decide) ub23_8_13 (by decide)

theorem ub23_9_14 : Z23UB 9 14 51 :=
  z23UB_of_del_row (by decide) ub23_8_14 (by decide)

theorem ub23_9_15 : Z23UB 9 15 54 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_9_16 : Z23UB 9 16 56 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_9_17 : Z23UB 9 17 58 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_9_18 : Z23UB 9 18 60 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_9_19 : Z23UB 9 19 62 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_9_20 : Z23UB 9 20 64 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub33_10_20 : ZarankiewiczUpperBound 10 20 102 :=
  z33UB_of_roman_row_filtered (U_del := 93) (q := 5) (den := 1) (num := 3) (beta := 12)
    ub33_9_20 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58, 60, 62, 64] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | 15, _ => ub23_9_15
      | 16, _ => ub23_9_16
      | 17, _ => ub23_9_17
      | 18, _ => ub23_9_18
      | 19, _ => ub23_9_19
      | 20, _ => ub23_9_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 103 ≤ 93 + d → 1 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58, 60, 62, 64] : List Nat).getD k 0) d ≤ 3 * d + 12) rfl)
    (by decide) (by decide)

theorem ub23_10_0 : Z23UB 10 0 0 :=
  z23UB_base

theorem ub23_10_1 : Z23UB 10 1 10 :=
  z23UB_base

theorem ub23_10_2 : Z23UB 10 2 20 :=
  z23UB_base

theorem ub23_10_3 : Z23UB 10 3 21 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_10_4 : Z23UB 10 4 24 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_10_5 : Z23UB 10 5 30 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_10_6 : Z23UB 10 6 33 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_10_7 : Z23UB 10 7 37 :=
  z23UB_of_del_row (by decide) ub23_9_7 (by decide)

theorem ub23_10_8 : Z23UB 10 8 41 :=
  z23UB_of_del_row (by decide) ub23_9_8 (by decide)

theorem ub23_10_9 : Z23UB 10 9 43 :=
  z23UB_of_del_row (by decide) ub23_9_9 (by decide)

theorem ub23_10_10 : Z23UB 10 10 46 :=
  z23UB_of_del_row (by decide) ub23_9_10 (by decide)

theorem ub23_10_11 : Z23UB 10 11 50 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_10_12 : Z23UB 10 12 51 :=
  z23UB_of_del_row (by decide) ub23_9_12 (by decide)

theorem ub23_10_13 : Z23UB 10 13 54 :=
  z23UB_of_del_row (by decide) ub23_9_13 (by decide)

theorem ub23_10_14 : Z23UB 10 14 56 :=
  z23UB_of_del_row (by decide) ub23_9_14 (by decide)

theorem ub23_10_15 : Z23UB 10 15 60 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_10_16 : Z23UB 10 16 62 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_10_17 : Z23UB 10 17 64 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_10_18 : Z23UB 10 18 66 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_10_19 : Z23UB 10 19 68 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_10_20 : Z23UB 10 20 70 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub33_11_20 : ZarankiewiczUpperBound 11 20 111 :=
  z33UB_of_roman_row_filtered (U_del := 102) (q := 5) (den := 1) (num := 4) (beta := 6)
    ub33_10_20 (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54, 56, 60, 62, 64, 66, 68, 70] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_10_0
      | 1, _ => ub23_10_1
      | 2, _ => ub23_10_2
      | 3, _ => ub23_10_3
      | 4, _ => ub23_10_4
      | 5, _ => ub23_10_5
      | 6, _ => ub23_10_6
      | 7, _ => ub23_10_7
      | 8, _ => ub23_10_8
      | 9, _ => ub23_10_9
      | 10, _ => ub23_10_10
      | 11, _ => ub23_10_11
      | 12, _ => ub23_10_12
      | 13, _ => ub23_10_13
      | 14, _ => ub23_10_14
      | 15, _ => ub23_10_15
      | 16, _ => ub23_10_16
      | 17, _ => ub23_10_17
      | 18, _ => ub23_10_18
      | 19, _ => ub23_10_19
      | 20, _ => ub23_10_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 112 ≤ 102 + d → 1 * (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54, 56, 60, 62, 64, 66, 68, 70] : List Nat).getD k 0) d ≤ 4 * d + 6) rfl)
    (by decide) (by decide)

theorem ub33_11_21 : ZarankiewiczUpperBound 11 21 116 :=
  z33UB_symm (z33UB_of_del_row (by decide) (z33UB_symm ub33_11_20) (by decide))

theorem ub33_12_21 : ZarankiewiczUpperBound 12 21 126 :=
  z33UB_of_del_row (by decide) ub33_11_21 (by decide)

theorem ub23_12_0 : Z23UB 12 0 0 :=
  z23UB_base

theorem ub23_12_1 : Z23UB 12 1 12 :=
  z23UB_base

theorem ub23_12_2 : Z23UB 12 2 24 :=
  z23UB_base

theorem ub23_12_3 : Z23UB 12 3 25 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_12_4 : Z23UB 12 4 28 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_12_5 : Z23UB 12 5 34 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_12_6 : Z23UB 12 6 38 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_12_7 : Z23UB 12 7 43 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_0_7 : Z23UB 0 7 0 :=
  z23UB_base

theorem ub23_1_7 : Z23UB 1 7 7 :=
  z23UB_base

theorem ub23_2_7 : Z23UB 2 7 9 :=
  z23UB_of_kst_cols (q := 1) (by decide)

theorem ub23_3_7 : Z23UB 3 7 13 :=
  z23UB_of_kst_cols (q := 1) (by decide)

theorem ub23_4_7 : Z23UB 4 7 16 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub23_5_7 : Z23UB 5 7 20 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub23_6_7 : Z23UB 6 7 24 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_7_7 : Z23UB 7 7 28 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub22_7_9 : Z22UB 7 9 24 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_9_7 : Z22UB 9 7 24 :=
  z22UB_symm ub22_7_9

theorem ub22_7_10 : Z22UB 7 10 25 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_10_7 : Z22UB 10 7 25 :=
  z22UB_symm ub22_7_10

theorem ub22_7_11 : Z22UB 7 11 27 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_11_7 : Z22UB 11 7 27 :=
  z22UB_symm ub22_7_11

theorem ub23_11_7 : Z23UB 11 7 40 :=
  z23UB_of_del_row (by decide) ub23_10_7 (by decide)

theorem ub23_11_8 : Z23UB 11 8 44 :=
  z23UB_of_split_col (by decide) (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22, 24, 25, 27] : List Nat).getD k 0) (fun k => ([0, 7, 9, 13, 16, 20, 24, 28, 31, 34, 37, 40] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub22_0_7
      | 1, _ => ub22_1_7
      | 2, _ => ub22_2_7
      | 3, _ => ub22_3_7
      | 4, _ => ub22_4_7
      | 5, _ => ub22_5_7
      | 6, _ => ub22_6_7
      | 7, _ => ub22_7_7
      | 8, _ => ub22_8_7
      | 9, _ => ub22_9_7
      | 10, _ => ub22_10_7
      | 11, _ => ub22_11_7
      | _ + 12, hk => absurd hk (by omega))
    (fun k hk => match k, hk with
      | 0, _ => ub23_0_7
      | 1, _ => ub23_1_7
      | 2, _ => ub23_2_7
      | 3, _ => ub23_3_7
      | 4, _ => ub23_4_7
      | 5, _ => ub23_5_7
      | 6, _ => ub23_6_7
      | 7, _ => ub23_7_7
      | 8, _ => ub23_8_7
      | 9, _ => ub23_9_7
      | 10, _ => ub23_10_7
      | 11, _ => ub23_11_7
      | _ + 12, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun e => 45 ≤ 8 * e → e + (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22, 24, 25, 27] : List Nat).getD k 0) e + (fun k => ([0, 7, 9, 13, 16, 20, 24, 28, 31, 34, 37, 40] : List Nat).getD k 0) (11 - e) ≤ 44) rfl)

theorem ub23_12_8 : Z23UB 12 8 48 :=
  z23UB_of_del_row (by decide) ub23_11_8 (by decide)

theorem ub23_11_9 : Z23UB 11 9 47 :=
  z23UB_of_del_row (by decide) ub23_10_9 (by decide)

theorem ub23_12_9 : Z23UB 12 9 51 :=
  z23UB_of_del_row (by decide) ub23_11_9 (by decide)

theorem ub23_11_10 : Z23UB 11 10 50 :=
  z23UB_of_del_row (by decide) ub23_10_10 (by decide)

theorem ub23_12_10 : Z23UB 12 10 53 :=
  z23_12_10_le_53 ub23_11_10

theorem ub23_12_11 : Z23UB 12 11 58 :=
  z23UB_of_del_col (by decide) ub23_12_10 (by decide)

theorem ub23_11_12 : Z23UB 11 12 56 :=
  z23UB_of_del_row (by decide) ub23_10_12 (by decide)

theorem ub22_6_11 : Z22UB 6 11 24 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub23_12_12 : Z23UB 12 12 60 :=
  z23UB_12_12_60 ub23_11_12 ub22_6_11 ub22_7_11

theorem ub23_11_13 : Z23UB 11 13 59 :=
  z23UB_of_del_row (by decide) ub23_10_13 (by decide)

theorem ub23_12_13 : Z23UB 12 13 64 :=
  z23UB_of_del_row (by decide) ub23_11_13 (by decide)

theorem ub23_11_14 : Z23UB 11 14 61 :=
  z23UB_of_del_row (by decide) ub23_10_14 (by decide)

theorem ub23_12_14 : Z23UB 12 14 66 :=
  z23UB_of_del_row (by decide) ub23_11_14 (by decide)

theorem ub23_12_15 : Z23UB 12 15 70 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_12_16 : Z23UB 12 16 73 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_12_17 : Z23UB 12 17 75 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_12_18 : Z23UB 12 18 78 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_12_19 : Z23UB 12 19 80 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_11_20 : Z23UB 11 20 76 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_12_20 : Z23UB 12 20 82 :=
  z23UB_of_del_row (by decide) ub23_11_20 (by decide)

theorem ub23_12_21 : Z23UB 12 21 85 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_13_21 : ZarankiewiczUpperBound 13 21 133 :=
  z33UB_of_roman_row_filtered (U_del := 126) (q := 6) (den := 3) (num := 10) (beta := 64)
    ub33_12_21 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82, 85] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | 14, _ => ub23_12_14
      | 15, _ => ub23_12_15
      | 16, _ => ub23_12_16
      | 17, _ => ub23_12_17
      | 18, _ => ub23_12_18
      | 19, _ => ub23_12_19
      | 20, _ => ub23_12_20
      | 21, _ => ub23_12_21
      | _ + 22, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 134 ≤ 126 + d → 3 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82, 85] : List Nat).getD k 0) d ≤ 10 * d + 64) rfl)
    (by decide) (by decide)

theorem ub23_11_0 : Z23UB 11 0 0 :=
  z23UB_base

theorem ub23_11_1 : Z23UB 11 1 11 :=
  z23UB_base

theorem ub23_11_2 : Z23UB 11 2 22 :=
  z23UB_base

theorem ub23_11_3 : Z23UB 11 3 23 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_11_4 : Z23UB 11 4 26 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_11_5 : Z23UB 11 5 32 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_11_6 : Z23UB 11 6 36 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_11_11 : Z23UB 11 11 55 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_11_15 : Z23UB 11 15 65 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_11_16 : Z23UB 11 16 67 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_11_17 : Z23UB 11 17 70 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_11_18 : Z23UB 11 18 72 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_11_19 : Z23UB 11 19 74 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub33_12_20 : ZarankiewiczUpperBound 12 20 120 :=
  z33UB_of_roman_row_filtered (U_del := 111) (q := 6) (den := 1) (num := 5) (beta := 0)
    ub33_11_20 (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67, 70, 72, 74, 76] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_11_0
      | 1, _ => ub23_11_1
      | 2, _ => ub23_11_2
      | 3, _ => ub23_11_3
      | 4, _ => ub23_11_4
      | 5, _ => ub23_11_5
      | 6, _ => ub23_11_6
      | 7, _ => ub23_11_7
      | 8, _ => ub23_11_8
      | 9, _ => ub23_11_9
      | 10, _ => ub23_11_10
      | 11, _ => ub23_11_11
      | 12, _ => ub23_11_12
      | 13, _ => ub23_11_13
      | 14, _ => ub23_11_14
      | 15, _ => ub23_11_15
      | 16, _ => ub23_11_16
      | 17, _ => ub23_11_17
      | 18, _ => ub23_11_18
      | 19, _ => ub23_11_19
      | 20, _ => ub23_11_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 121 ≤ 111 + d → 1 * (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67, 70, 72, 74, 76] : List Nat).getD k 0) d ≤ 5 * d + 0) rfl)
    (by decide) (by decide)

theorem ub33_13_20 : ZarankiewiczUpperBound 13 20 128 :=
  z33UB_of_roman_row_filtered (U_del := 120) (q := 6) (den := 2) (num := 7) (beta := 39)
    ub33_12_20 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | 14, _ => ub23_12_14
      | 15, _ => ub23_12_15
      | 16, _ => ub23_12_16
      | 17, _ => ub23_12_17
      | 18, _ => ub23_12_18
      | 19, _ => ub23_12_19
      | 20, _ => ub23_12_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 129 ≤ 120 + d → 2 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82] : List Nat).getD k 0) d ≤ 7 * d + 39) rfl)
    (by decide) (by decide)

theorem ub23_13_0 : Z23UB 13 0 0 :=
  z23UB_base

theorem ub23_13_1 : Z23UB 13 1 13 :=
  z23UB_base

theorem ub23_13_2 : Z23UB 13 2 26 :=
  z23UB_base

theorem ub23_13_3 : Z23UB 13 3 27 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_13_4 : Z23UB 13 4 30 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_13_5 : Z23UB 13 5 36 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_13_6 : Z23UB 13 6 41 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_13_7 : Z23UB 13 7 46 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_13_8 : Z23UB 13 8 52 :=
  z23UB_of_kst_rows (q := 4) (by decide)

theorem ub22_0_8 : Z22UB 0 8 0 :=
  z22UB_base

theorem ub22_1_8 : Z22UB 1 8 8 :=
  z22UB_base

theorem ub22_2_8 : Z22UB 2 8 9 :=
  z22UB_symm (z22UB_of_kst_rows (q := 1) (by decide))

theorem ub22_3_8 : Z22UB 3 8 11 :=
  z22UB_symm (z22UB_of_kst_rows (q := 1) (by decide))

theorem ub22_4_8 : Z22UB 4 8 14 :=
  z22UB_symm (z22UB_of_kst_rows (q := 1) (by decide))

theorem ub22_5_8 : Z22UB 5 8 17 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_6_8 : Z22UB 6 8 19 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_7_0 : Z22UB 7 0 0 :=
  z22UB_base

theorem ub22_7_1 : Z22UB 7 1 7 :=
  z22UB_base

theorem ub22_7_2 : Z22UB 7 2 8 :=
  z22UB_symm ub22_2_7

theorem ub22_7_3 : Z22UB 7 3 10 :=
  z22UB_symm ub22_3_7

theorem ub22_7_4 : Z22UB 7 4 13 :=
  z22UB_symm ub22_4_7

theorem ub22_7_5 : Z22UB 7 5 15 :=
  z22UB_symm ub22_5_7

theorem ub22_7_6 : Z22UB 7 6 18 :=
  z22UB_symm ub22_6_7

theorem ub22_8_8 : Z22UB 8 8 24 :=
  z22UB_of_split_row (by decide) (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub22_7_0
      | 1, _ => ub22_7_1
      | 2, _ => ub22_7_2
      | 3, _ => ub22_7_3
      | 4, _ => ub22_7_4
      | 5, _ => ub22_7_5
      | 6, _ => ub22_7_6
      | 7, _ => ub22_7_7
      | 8, _ => ub22_7_8
      | _ + 9, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 25 ≤ 8 * d → d + (8 - 1) + (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22] : List Nat).getD k 0) (8 - d) ≤ 24) rfl)

theorem ub22_8_9 : Z22UB 8 9 26 :=
  z22UB_of_split_row (by decide) (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22, 24] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub22_7_0
      | 1, _ => ub22_7_1
      | 2, _ => ub22_7_2
      | 3, _ => ub22_7_3
      | 4, _ => ub22_7_4
      | 5, _ => ub22_7_5
      | 6, _ => ub22_7_6
      | 7, _ => ub22_7_7
      | 8, _ => ub22_7_8
      | 9, _ => ub22_7_9
      | _ + 10, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 27 ≤ 8 * d → d + (8 - 1) + (fun k => ([0, 7, 8, 10, 13, 15, 18, 21, 22, 24] : List Nat).getD k 0) (9 - d) ≤ 26) rfl)

theorem ub22_9_8 : Z22UB 9 8 26 :=
  z22UB_symm ub22_8_9

theorem ub22_8_10 : Z22UB 8 10 28 :=
  z22UB_of_del_row (by decide) ub22_7_10 (by decide)

theorem ub22_10_8 : Z22UB 10 8 28 :=
  z22UB_symm ub22_8_10

theorem ub22_8_11 : Z22UB 8 11 30 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_11_8 : Z22UB 11 8 30 :=
  z22UB_symm ub22_8_11

theorem ub22_8_12 : Z22UB 8 12 32 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_12_8 : Z22UB 12 8 32 :=
  z22UB_symm ub22_8_12

theorem ub22_8_13 : Z22UB 8 13 33 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_13_8 : Z22UB 13 8 33 :=
  z22UB_symm ub22_8_13

theorem ub23_13_9 : Z23UB 13 9 54 :=
  z23UB_of_roman_col_filtered (U_del := 52) (q := 4) (den := 2) (num := 5) (beta := 9)
    ub23_13_8 (fun k => ([0, 8, 9, 11, 14, 17, 19, 22, 24, 26, 28, 30, 32, 33] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub22_0_8
      | 1, _ => ub22_1_8
      | 2, _ => ub22_2_8
      | 3, _ => ub22_3_8
      | 4, _ => ub22_4_8
      | 5, _ => ub22_5_8
      | 6, _ => ub22_6_8
      | 7, _ => ub22_7_8
      | 8, _ => ub22_8_8
      | 9, _ => ub22_9_8
      | 10, _ => ub22_10_8
      | 11, _ => ub22_11_8
      | 12, _ => ub22_12_8
      | 13, _ => ub22_13_8
      | _ + 14, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun e => 55 ≤ 52 + e → 2 * (fun k => ([0, 8, 9, 11, 14, 17, 19, 22, 24, 26, 28, 30, 32, 33] : List Nat).getD k 0) e ≤ 5 * e + 9) rfl)
    (by decide) (by decide)

theorem ub23_13_10 : Z23UB 13 10 56 :=
  z23_13_10_le_56 ub23_12_10

theorem ub23_13_11 : Z23UB 13 11 61 :=
  z23UB_of_del_col (by decide) ub23_13_10 (by decide)

theorem ub23_13_12 : Z23UB 13 12 64 :=
  z23UB_13_12_64 ub23_12_12 ub22_6_11 ub22_7_11

theorem ub23_13_13 : Z23UB 13 13 68 :=
  z23_13_13_le_68 ub23_12_13 ub23_13_12

theorem ub23_13_14 : Z23UB 13 14 71 :=
  z23UB_of_del_row (by decide) ub23_12_14 (by decide)

theorem ub23_13_15 : Z23UB 13 15 75 :=
  z23UB_of_del_row (by decide) ub23_12_15 (by decide)

theorem ub23_13_16 : Z23UB 13 16 79 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_13_17 : Z23UB 13 17 81 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_13_18 : Z23UB 13 18 84 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_13_19 : Z23UB 13 19 86 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_13_20 : Z23UB 13 20 88 :=
  z23UB_of_del_row (by decide) ub23_12_20 (by decide)

theorem ub33_14_20 : ZarankiewiczUpperBound 14 20 136 :=
  z33UB_of_roman_row_filtered (U_del := 128) (q := 6) (den := 1) (num := 4) (beta := 18)
    ub33_13_20 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | 18, _ => ub23_13_18
      | 19, _ => ub23_13_19
      | 20, _ => ub23_13_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 137 ≤ 128 + d → 1 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88] : List Nat).getD k 0) d ≤ 4 * d + 18) rfl)
    (by decide) (by decide)

theorem ub23_13_21 : Z23UB 13 21 91 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_14_21 : ZarankiewiczUpperBound 14 21 141 :=
  z33UB_of_roman_row_filtered (U_del := 133) (q := 6) (den := 1) (num := 4) (beta := 18)
    ub33_13_21 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88, 91] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | 18, _ => ub23_13_18
      | 19, _ => ub23_13_19
      | 20, _ => ub23_13_20
      | 21, _ => ub23_13_21
      | _ + 22, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 142 ≤ 133 + d → 1 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88, 91] : List Nat).getD k 0) d ≤ 4 * d + 18) rfl)
    (by decide) (by decide)

theorem ub33_12_22 : ZarankiewiczUpperBound 12 22 132 :=
  z33UB_symm (z33UB_of_kst_rows (q := 5) (by decide))

theorem ub23_11_22 : Z23UB 11 22 80 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_12_22 : Z23UB 12 22 87 :=
  z23UB_of_del_row (by decide) ub23_11_22 (by decide)

theorem ub33_13_22 : ZarankiewiczUpperBound 13 22 138 :=
  z33UB_of_roman_row_filtered (U_del := 132) (q := 6) (den := 1) (num := 3) (beta := 25)
    ub33_12_22 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82, 85, 87] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | 14, _ => ub23_12_14
      | 15, _ => ub23_12_15
      | 16, _ => ub23_12_16
      | 17, _ => ub23_12_17
      | 18, _ => ub23_12_18
      | 19, _ => ub23_12_19
      | 20, _ => ub23_12_20
      | 21, _ => ub23_12_21
      | 22, _ => ub23_12_22
      | _ + 23, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 139 ≤ 132 + d → 1 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82, 85, 87] : List Nat).getD k 0) d ≤ 3 * d + 25) rfl)
    (by decide) (by decide)

theorem ub23_13_22 : Z23UB 13 22 94 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_14_22 : ZarankiewiczUpperBound 14 22 146 :=
  z33UB_of_roman_row_filtered (U_del := 138) (q := 6) (den := 2) (num := 7) (beta := 46)
    ub33_13_22 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88, 91, 94] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | 18, _ => ub23_13_18
      | 19, _ => ub23_13_19
      | 20, _ => ub23_13_20
      | 21, _ => ub23_13_21
      | 22, _ => ub23_13_22
      | _ + 23, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 147 ≤ 138 + d → 2 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88, 91, 94] : List Nat).getD k 0) d ≤ 7 * d + 46) rfl)
    (by decide) (by decide)

theorem ub33_11_23 : ZarankiewiczUpperBound 11 23 125 :=
  z33UB_symm (z33UB_of_kst_rows (q := 5) (by decide))

theorem ub33_11_0 : ZarankiewiczUpperBound 11 0 0 :=
  z33UB_base

theorem ub33_11_1 : ZarankiewiczUpperBound 11 1 11 :=
  z33UB_base

theorem ub33_11_2 : ZarankiewiczUpperBound 11 2 22 :=
  z33UB_base

theorem ub33_3_11 : ZarankiewiczUpperBound 3 11 24 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_11_3 : ZarankiewiczUpperBound 11 3 24 :=
  z33UB_symm ub33_3_11

theorem ub33_4_11 : ZarankiewiczUpperBound 4 11 30 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_11_4 : ZarankiewiczUpperBound 11 4 30 :=
  z33UB_symm ub33_4_11

theorem ub33_5_11 : ZarankiewiczUpperBound 5 11 36 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_11_5 : ZarankiewiczUpperBound 11 5 36 :=
  z33UB_symm ub33_5_11

theorem ub33_6_11 : ZarankiewiczUpperBound 6 11 42 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_11_6 : ZarankiewiczUpperBound 11 6 42 :=
  z33UB_symm ub33_6_11

theorem ub33_7_11 : ZarankiewiczUpperBound 7 11 48 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_11_7 : ZarankiewiczUpperBound 11 7 48 :=
  z33UB_symm ub33_7_11

theorem ub33_8_11 : ZarankiewiczUpperBound 8 11 54 :=
  z33UB_of_del_row (by decide) ub33_7_11 (by decide)

theorem ub33_11_8 : ZarankiewiczUpperBound 11 8 54 :=
  z33UB_symm ub33_8_11

theorem ub33_9_11 : ZarankiewiczUpperBound 9 11 59 :=
  z33UB_of_roman_row_filtered (U_del := 54) (q := 5) (den := 1) (num := 4) (beta := 3)
    ub33_8_11 (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | 9, _ => ub23_8_9
      | 10, _ => ub23_8_10
      | 11, _ => ub23_8_11
      | _ + 12, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 60 ≤ 54 + d → 1 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40] : List Nat).getD k 0) d ≤ 4 * d + 3) rfl)
    (by decide) (by decide)

theorem ub33_11_9 : ZarankiewiczUpperBound 11 9 59 :=
  z33UB_symm ub33_9_11

theorem ub33_10_11 : ZarankiewiczUpperBound 10 11 65 :=
  z33UB_of_del_row (by decide) ub33_9_11 (by decide)

theorem ub33_11_10 : ZarankiewiczUpperBound 11 10 65 :=
  z33UB_symm ub33_10_11

theorem ub33_11_11 : ZarankiewiczUpperBound 11 11 70 :=
  z33UB_of_roman_row_filtered (U_del := 65) (q := 6) (den := 1) (num := 4) (beta := 9)
    ub33_10_11 (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_10_0
      | 1, _ => ub23_10_1
      | 2, _ => ub23_10_2
      | 3, _ => ub23_10_3
      | 4, _ => ub23_10_4
      | 5, _ => ub23_10_5
      | 6, _ => ub23_10_6
      | 7, _ => ub23_10_7
      | 8, _ => ub23_10_8
      | 9, _ => ub23_10_9
      | 10, _ => ub23_10_10
      | 11, _ => ub23_10_11
      | _ + 12, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 71 ≤ 65 + d → 1 * (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50] : List Nat).getD k 0) d ≤ 4 * d + 9) rfl)
    (by decide) (by decide)

theorem ub33_10_12 : ZarankiewiczUpperBound 10 12 70 :=
  z33UB_symm (z33UB_of_del_row (by decide) (z33UB_symm ub33_10_11) (by decide))

theorem ub33_11_12 : ZarankiewiczUpperBound 11 12 75 :=
  z33UB_of_roman_row_filtered (U_del := 70) (q := 6) (den := 1) (num := 4) (beta := 9)
    ub33_10_12 (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_10_0
      | 1, _ => ub23_10_1
      | 2, _ => ub23_10_2
      | 3, _ => ub23_10_3
      | 4, _ => ub23_10_4
      | 5, _ => ub23_10_5
      | 6, _ => ub23_10_6
      | 7, _ => ub23_10_7
      | 8, _ => ub23_10_8
      | 9, _ => ub23_10_9
      | 10, _ => ub23_10_10
      | 11, _ => ub23_10_11
      | 12, _ => ub23_10_12
      | _ + 13, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 76 ≤ 70 + d → 1 * (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51] : List Nat).getD k 0) d ≤ 4 * d + 9) rfl)
    (by decide) (by decide)

theorem ub33_8_13 : ZarankiewiczUpperBound 8 13 62 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_8_0 : ZarankiewiczUpperBound 8 0 0 :=
  z33UB_base

theorem ub33_8_1 : ZarankiewiczUpperBound 8 1 8 :=
  z33UB_base

theorem ub33_8_2 : ZarankiewiczUpperBound 8 2 16 :=
  z33UB_base

theorem ub33_3_8 : ZarankiewiczUpperBound 3 8 18 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_8_3 : ZarankiewiczUpperBound 8 3 18 :=
  z33UB_symm ub33_3_8

theorem ub33_4_8 : ZarankiewiczUpperBound 4 8 24 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_8_4 : ZarankiewiczUpperBound 8 4 24 :=
  z33UB_symm ub33_4_8

theorem ub33_5_8 : ZarankiewiczUpperBound 5 8 28 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_8_5 : ZarankiewiczUpperBound 8 5 28 :=
  z33UB_symm ub33_5_8

theorem ub23_5_0 : Z23UB 5 0 0 :=
  z23UB_base

theorem ub23_5_1 : Z23UB 5 1 5 :=
  z23UB_base

theorem ub23_5_2 : Z23UB 5 2 10 :=
  z23UB_base

theorem ub23_5_3 : Z23UB 5 3 11 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_5_4 : Z23UB 5 4 14 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_5_5 : Z23UB 5 5 16 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_5_8 : Z23UB 5 8 22 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub33_6_8 : ZarankiewiczUpperBound 6 8 32 :=
  z33UB_of_roman_row_filtered (U_del := 28) (q := 4) (den := 1) (num := 2) (beta := 6)
    ub33_5_8 (fun k => ([0, 5, 10, 11, 14, 16, 18, 20, 22] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_5_0
      | 1, _ => ub23_5_1
      | 2, _ => ub23_5_2
      | 3, _ => ub23_5_3
      | 4, _ => ub23_5_4
      | 5, _ => ub23_5_5
      | 6, _ => ub23_5_6
      | 7, _ => ub23_5_7
      | 8, _ => ub23_5_8
      | _ + 9, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 33 ≤ 28 + d → 1 * (fun k => ([0, 5, 10, 11, 14, 16, 18, 20, 22] : List Nat).getD k 0) d ≤ 2 * d + 6) rfl)
    (by decide) (by decide)

theorem ub33_8_6 : ZarankiewiczUpperBound 8 6 32 :=
  z33UB_symm ub33_6_8

theorem ub33_7_8 : ZarankiewiczUpperBound 7 8 37 :=
  z33UB_of_del_row (by decide) ub33_6_8 (by decide)

theorem ub33_8_7 : ZarankiewiczUpperBound 8 7 37 :=
  z33UB_symm ub33_7_8

theorem ub33_8_8 : ZarankiewiczUpperBound 8 8 42 :=
  z33UB_of_del_row (by decide) ub33_7_8 (by decide)

theorem ub33_8_9 : ZarankiewiczUpperBound 8 9 45 :=
  z33UB_symm (z33UB_of_roman_row_filtered (U_del := 42) (q := 5) (den := 2) (num := 7) (beta := 13)
    (z33UB_symm ub33_8_8) (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | _ + 9, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun e => 46 ≤ 42 + e → 2 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33] : List Nat).getD k 0) e ≤ 7 * e + 13) rfl)
    (by decide) (by decide))

theorem ub33_5_10 : ZarankiewiczUpperBound 5 10 33 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_6_10 : ZarankiewiczUpperBound 6 10 39 :=
  z33UB_of_del_row (by decide) ub33_5_10 (by decide)

theorem ub23_6_0 : Z23UB 6 0 0 :=
  z23UB_base

theorem ub23_6_1 : Z23UB 6 1 6 :=
  z23UB_base

theorem ub23_6_2 : Z23UB 6 2 12 :=
  z23UB_base

theorem ub23_6_3 : Z23UB 6 3 13 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_6_4 : Z23UB 6 4 16 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_6_5 : Z23UB 6 5 19 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_6_8 : Z23UB 6 8 26 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub23_6_10 : Z23UB 6 10 30 :=
  z23UB_of_kst_cols (q := 2) (by decide)

theorem ub33_7_10 : ZarankiewiczUpperBound 7 10 44 :=
  z33UB_of_roman_row_filtered (U_del := 39) (q := 4) (den := 1) (num := 3) (beta := 3)
    ub33_6_10 (fun k => ([0, 6, 12, 13, 16, 19, 21, 24, 26, 27, 30] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_6_0
      | 1, _ => ub23_6_1
      | 2, _ => ub23_6_2
      | 3, _ => ub23_6_3
      | 4, _ => ub23_6_4
      | 5, _ => ub23_6_5
      | 6, _ => ub23_6_6
      | 7, _ => ub23_6_7
      | 8, _ => ub23_6_8
      | 9, _ => ub23_6_9
      | 10, _ => ub23_6_10
      | _ + 11, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 45 ≤ 39 + d → 1 * (fun k => ([0, 6, 12, 13, 16, 19, 21, 24, 26, 27, 30] : List Nat).getD k 0) d ≤ 3 * d + 3) rfl)
    (by decide) (by decide)

theorem ub33_8_10 : ZarankiewiczUpperBound 8 10 50 :=
  z33UB_of_del_row (by decide) ub33_7_10 (by decide)

theorem ub33_8_12 : ZarankiewiczUpperBound 8 12 58 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_9_13 : ZarankiewiczUpperBound 9 13 67 :=
  z33UB_of_roman_row_split_filtered (U_del := 62) (q := 5) (den := 1) (num := 2) (beta := 17)
    ub33_8_13 (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | 9, _ => ub23_8_9
      | 10, _ => ub23_8_10
      | 11, _ => ub23_8_11
      | 12, _ => ub23_8_12
      | 13, _ => ub23_8_13
      | _ + 14, hk => absurd hk (by omega))
    (fun k => ([0, 8, 16, 18, 24, 28, 32, 37, 42, 45, 50, 54, 58, 62] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_8_0
      | 1, _ => ub33_8_1
      | 2, _ => ub33_8_2
      | 3, _ => ub33_8_3
      | 4, _ => ub33_8_4
      | 5, _ => ub33_8_5
      | 6, _ => ub33_8_6
      | 7, _ => ub33_8_7
      | 8, _ => ub33_8_8
      | 9, _ => ub33_8_9
      | 10, _ => ub33_8_10
      | 11, _ => ub33_8_11
      | 12, _ => ub33_8_12
      | 13, _ => ub33_8_13
      | _ + 14, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 68 ≤ 62 + d → 68 ≤ d + (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44] : List Nat).getD k 0) d + (fun k => ([0, 8, 16, 18, 24, 28, 32, 37, 42, 45, 50, 54, 58, 62] : List Nat).getD k 0) (13 - d) → 1 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44] : List Nat).getD k 0) d ≤ 2 * d + 17) rfl)
    (by decide) (by decide)

theorem ub33_10_13 : ZarankiewiczUpperBound 10 13 74 :=
  z33UB_of_del_row (by decide) ub33_9_13 (by decide)

theorem ub33_11_13 : ZarankiewiczUpperBound 11 13 80 :=
  z33UB_of_roman_row_filtered (U_del := 74) (q := 6) (den := 1) (num := 4) (beta := 9)
    ub33_10_13 (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_10_0
      | 1, _ => ub23_10_1
      | 2, _ => ub23_10_2
      | 3, _ => ub23_10_3
      | 4, _ => ub23_10_4
      | 5, _ => ub23_10_5
      | 6, _ => ub23_10_6
      | 7, _ => ub23_10_7
      | 8, _ => ub23_10_8
      | 9, _ => ub23_10_9
      | 10, _ => ub23_10_10
      | 11, _ => ub23_10_11
      | 12, _ => ub23_10_12
      | 13, _ => ub23_10_13
      | _ + 14, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 81 ≤ 74 + d → 1 * (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54] : List Nat).getD k 0) d ≤ 4 * d + 9) rfl)
    (by decide) (by decide)

theorem ub33_9_14 : ZarankiewiczUpperBound 9 14 72 :=
  z33UB_symm (z33UB_of_kst_rows (q := 5) (by decide))

theorem ub33_10_14 : ZarankiewiczUpperBound 10 14 78 :=
  z33UB_of_roman_row_filtered (U_del := 72) (q := 5) (den := 1) (num := 3) (beta := 13)
    ub33_9_14 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | _ + 15, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 79 ≤ 72 + d → 1 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51] : List Nat).getD k 0) d ≤ 3 * d + 13) rfl)
    (by decide) (by decide)

theorem ub33_11_14 : ZarankiewiczUpperBound 11 14 85 :=
  z33UB_of_del_row (by decide) ub33_10_14 (by decide)

theorem ub33_8_15 : ZarankiewiczUpperBound 8 15 68 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_9_15 : ZarankiewiczUpperBound 9 15 75 :=
  z33UB_of_roman_row_filtered (U_del := 68) (q := 5) (den := 1) (num := 3) (beta := 9)
    ub33_8_15 (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | 9, _ => ub23_8_9
      | 10, _ => ub23_8_10
      | 11, _ => ub23_8_11
      | 12, _ => ub23_8_12
      | 13, _ => ub23_8_13
      | 14, _ => ub23_8_14
      | 15, _ => ub23_8_15
      | _ + 16, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 76 ≤ 68 + d → 1 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48] : List Nat).getD k 0) d ≤ 3 * d + 9) rfl)
    (by decide) (by decide)

theorem ub33_10_15 : ZarankiewiczUpperBound 10 15 82 :=
  z33UB_of_roman_row_filtered (U_del := 75) (q := 5) (den := 1) (num := 3) (beta := 13)
    ub33_9_15 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | 15, _ => ub23_9_15
      | _ + 16, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 83 ≤ 75 + d → 1 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54] : List Nat).getD k 0) d ≤ 3 * d + 13) rfl)
    (by decide) (by decide)

theorem ub33_11_15 : ZarankiewiczUpperBound 11 15 90 :=
  z33UB_of_del_row (by decide) ub33_10_15 (by decide)

theorem ub33_8_16 : ZarankiewiczUpperBound 8 16 72 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_9_16 : ZarankiewiczUpperBound 9 16 79 :=
  z33UB_of_roman_row_filtered (U_del := 72) (q := 5) (den := 2) (num := 5) (beta := 26)
    ub33_8_16 (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48, 50] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | 9, _ => ub23_8_9
      | 10, _ => ub23_8_10
      | 11, _ => ub23_8_11
      | 12, _ => ub23_8_12
      | 13, _ => ub23_8_13
      | 14, _ => ub23_8_14
      | 15, _ => ub23_8_15
      | 16, _ => ub23_8_16
      | _ + 17, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 80 ≤ 72 + d → 2 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48, 50] : List Nat).getD k 0) d ≤ 5 * d + 26) rfl)
    (by decide) (by decide)

theorem ub33_10_16 : ZarankiewiczUpperBound 10 16 86 :=
  z33UB_of_roman_row_filtered (U_del := 79) (q := 5) (den := 3) (num := 8) (beta := 47)
    ub33_9_16 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | 15, _ => ub23_9_15
      | 16, _ => ub23_9_16
      | _ + 17, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 87 ≤ 79 + d → 3 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56] : List Nat).getD k 0) d ≤ 8 * d + 47) rfl)
    (by decide) (by decide)

theorem ub33_11_16 : ZarankiewiczUpperBound 11 16 94 :=
  z33UB_of_del_row (by decide) ub33_10_16 (by decide)

theorem ub33_9_17 : ZarankiewiczUpperBound 9 17 83 :=
  z33UB_symm (z33UB_of_del_row (by decide) (z33UB_symm ub33_9_16) (by decide))

theorem ub33_10_17 : ZarankiewiczUpperBound 10 17 90 :=
  z33UB_of_roman_row_filtered (U_del := 83) (q := 5) (den := 3) (num := 8) (beta := 47)
    ub33_9_17 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | 15, _ => ub23_9_15
      | 16, _ => ub23_9_16
      | 17, _ => ub23_9_17
      | _ + 18, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 91 ≤ 83 + d → 3 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58] : List Nat).getD k 0) d ≤ 8 * d + 47) rfl)
    (by decide) (by decide)

theorem ub33_11_17 : ZarankiewiczUpperBound 11 17 98 :=
  z33UB_of_roman_row_filtered (U_del := 90) (q := 5) (den := 1) (num := 4) (beta := 7)
    ub33_10_17 (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54, 56, 60, 62, 64] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_10_0
      | 1, _ => ub23_10_1
      | 2, _ => ub23_10_2
      | 3, _ => ub23_10_3
      | 4, _ => ub23_10_4
      | 5, _ => ub23_10_5
      | 6, _ => ub23_10_6
      | 7, _ => ub23_10_7
      | 8, _ => ub23_10_8
      | 9, _ => ub23_10_9
      | 10, _ => ub23_10_10
      | 11, _ => ub23_10_11
      | 12, _ => ub23_10_12
      | 13, _ => ub23_10_13
      | 14, _ => ub23_10_14
      | 15, _ => ub23_10_15
      | 16, _ => ub23_10_16
      | 17, _ => ub23_10_17
      | _ + 18, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 99 ≤ 90 + d → 1 * (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54, 56, 60, 62, 64] : List Nat).getD k 0) d ≤ 4 * d + 7) rfl)
    (by decide) (by decide)

theorem ub33_8_18 : ZarankiewiczUpperBound 8 18 78 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_9_18 : ZarankiewiczUpperBound 9 18 86 :=
  z33UB_of_roman_row_filtered (U_del := 78) (q := 4) (den := 1) (num := 3) (beta := 8)
    ub33_8_18 (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48, 50, 52, 54] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_8_0
      | 1, _ => ub23_8_1
      | 2, _ => ub23_8_2
      | 3, _ => ub23_8_3
      | 4, _ => ub23_8_4
      | 5, _ => ub23_8_5
      | 6, _ => ub23_8_6
      | 7, _ => ub23_8_7
      | 8, _ => ub23_8_8
      | 9, _ => ub23_8_9
      | 10, _ => ub23_8_10
      | 11, _ => ub23_8_11
      | 12, _ => ub23_8_12
      | 13, _ => ub23_8_13
      | 14, _ => ub23_8_14
      | 15, _ => ub23_8_15
      | 16, _ => ub23_8_16
      | 17, _ => ub23_8_17
      | 18, _ => ub23_8_18
      | _ + 19, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 87 ≤ 78 + d → 1 * (fun k => ([0, 8, 16, 17, 20, 24, 27, 31, 33, 35, 38, 40, 42, 44, 46, 48, 50, 52, 54] : List Nat).getD k 0) d ≤ 3 * d + 8) rfl)
    (by decide) (by decide)

theorem ub33_10_18 : ZarankiewiczUpperBound 10 18 94 :=
  z33UB_of_roman_row_filtered (U_del := 86) (q := 5) (den := 1) (num := 3) (beta := 12)
    ub33_9_18 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58, 60] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | 15, _ => ub23_9_15
      | 16, _ => ub23_9_16
      | 17, _ => ub23_9_17
      | 18, _ => ub23_9_18
      | _ + 19, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 95 ≤ 86 + d → 1 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58, 60] : List Nat).getD k 0) d ≤ 3 * d + 12) rfl)
    (by decide) (by decide)

theorem ub33_11_18 : ZarankiewiczUpperBound 11 18 102 :=
  z33UB_of_roman_row_filtered (U_del := 94) (q := 5) (den := 1) (num := 4) (beta := 7)
    ub33_10_18 (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54, 56, 60, 62, 64, 66] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_10_0
      | 1, _ => ub23_10_1
      | 2, _ => ub23_10_2
      | 3, _ => ub23_10_3
      | 4, _ => ub23_10_4
      | 5, _ => ub23_10_5
      | 6, _ => ub23_10_6
      | 7, _ => ub23_10_7
      | 8, _ => ub23_10_8
      | 9, _ => ub23_10_9
      | 10, _ => ub23_10_10
      | 11, _ => ub23_10_11
      | 12, _ => ub23_10_12
      | 13, _ => ub23_10_13
      | 14, _ => ub23_10_14
      | 15, _ => ub23_10_15
      | 16, _ => ub23_10_16
      | 17, _ => ub23_10_17
      | 18, _ => ub23_10_18
      | _ + 19, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 103 ≤ 94 + d → 1 * (fun k => ([0, 10, 20, 21, 24, 30, 33, 37, 41, 43, 46, 50, 51, 54, 56, 60, 62, 64, 66] : List Nat).getD k 0) d ≤ 4 * d + 7) rfl)
    (by decide) (by decide)

theorem ub33_9_19 : ZarankiewiczUpperBound 9 19 90 :=
  z33UB_symm (z33UB_of_del_row (by decide) (z33UB_symm ub33_9_18) (by decide))

theorem ub33_10_19 : ZarankiewiczUpperBound 10 19 98 :=
  z33UB_of_roman_row_filtered (U_del := 90) (q := 5) (den := 1) (num := 3) (beta := 12)
    ub33_9_19 (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58, 60, 62] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_9_0
      | 1, _ => ub23_9_1
      | 2, _ => ub23_9_2
      | 3, _ => ub23_9_3
      | 4, _ => ub23_9_4
      | 5, _ => ub23_9_5
      | 6, _ => ub23_9_6
      | 7, _ => ub23_9_7
      | 8, _ => ub23_9_8
      | 9, _ => ub23_9_9
      | 10, _ => ub23_9_10
      | 11, _ => ub23_9_11
      | 12, _ => ub23_9_12
      | 13, _ => ub23_9_13
      | 14, _ => ub23_9_14
      | 15, _ => ub23_9_15
      | 16, _ => ub23_9_16
      | 17, _ => ub23_9_17
      | 18, _ => ub23_9_18
      | 19, _ => ub23_9_19
      | _ + 20, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 99 ≤ 90 + d → 1 * (fun k => ([0, 9, 18, 19, 22, 27, 30, 34, 37, 39, 42, 45, 46, 49, 51, 54, 56, 58, 60, 62] : List Nat).getD k 0) d ≤ 3 * d + 12) rfl)
    (by decide) (by decide)

theorem ub33_11_19 : ZarankiewiczUpperBound 11 19 107 :=
  z33UB_of_del_row (by decide) ub33_10_19 (by decide)

theorem ub23_11_21 : Z23UB 11 21 78 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub33_11_22 : ZarankiewiczUpperBound 11 22 121 :=
  z33UB_symm (z33UB_of_kst_rows (q := 5) (by decide))

theorem ub23_11_23 : Z23UB 11 23 82 :=
  z23UB_of_kst_cols (q := 3) (by decide)

theorem ub33_12_23 : ZarankiewiczUpperBound 12 23 135 :=
  z33UB_of_roman_row_split_filtered (U_del := 125) (q := 5) (den := 1) (num := 2) (beta := 33)
    ub33_11_23 (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67, 70, 72, 74, 76, 78, 80, 82] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_11_0
      | 1, _ => ub23_11_1
      | 2, _ => ub23_11_2
      | 3, _ => ub23_11_3
      | 4, _ => ub23_11_4
      | 5, _ => ub23_11_5
      | 6, _ => ub23_11_6
      | 7, _ => ub23_11_7
      | 8, _ => ub23_11_8
      | 9, _ => ub23_11_9
      | 10, _ => ub23_11_10
      | 11, _ => ub23_11_11
      | 12, _ => ub23_11_12
      | 13, _ => ub23_11_13
      | 14, _ => ub23_11_14
      | 15, _ => ub23_11_15
      | 16, _ => ub23_11_16
      | 17, _ => ub23_11_17
      | 18, _ => ub23_11_18
      | 19, _ => ub23_11_19
      | 20, _ => ub23_11_20
      | 21, _ => ub23_11_21
      | 22, _ => ub23_11_22
      | 23, _ => ub23_11_23
      | _ + 24, hk => absurd hk (by omega))
    (fun k => ([0, 11, 22, 24, 30, 36, 42, 48, 54, 59, 65, 70, 75, 80, 85, 90, 94, 98, 102, 107, 111, 116, 121, 125] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_11_0
      | 1, _ => ub33_11_1
      | 2, _ => ub33_11_2
      | 3, _ => ub33_11_3
      | 4, _ => ub33_11_4
      | 5, _ => ub33_11_5
      | 6, _ => ub33_11_6
      | 7, _ => ub33_11_7
      | 8, _ => ub33_11_8
      | 9, _ => ub33_11_9
      | 10, _ => ub33_11_10
      | 11, _ => ub33_11_11
      | 12, _ => ub33_11_12
      | 13, _ => ub33_11_13
      | 14, _ => ub33_11_14
      | 15, _ => ub33_11_15
      | 16, _ => ub33_11_16
      | 17, _ => ub33_11_17
      | 18, _ => ub33_11_18
      | 19, _ => ub33_11_19
      | 20, _ => ub33_11_20
      | 21, _ => ub33_11_21
      | 22, _ => ub33_11_22
      | 23, _ => ub33_11_23
      | _ + 24, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 136 ≤ 125 + d → 136 ≤ d + (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67, 70, 72, 74, 76, 78, 80, 82] : List Nat).getD k 0) d + (fun k => ([0, 11, 22, 24, 30, 36, 42, 48, 54, 59, 65, 70, 75, 80, 85, 90, 94, 98, 102, 107, 111, 116, 121, 125] : List Nat).getD k 0) (23 - d) → 1 * (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67, 70, 72, 74, 76, 78, 80, 82] : List Nat).getD k 0) d ≤ 2 * d + 33) rfl)
    (by decide) (by decide)

theorem ub23_12_23 : Z23UB 12 23 89 :=
  z23UB_of_del_row (by decide) ub23_11_23 (by decide)

theorem ub33_13_23 : ZarankiewiczUpperBound 13 23 143 :=
  z33UB_of_roman_row_filtered (U_del := 135) (q := 6) (den := 1) (num := 3) (beta := 25)
    ub33_12_23 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82, 85, 87, 89] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | 14, _ => ub23_12_14
      | 15, _ => ub23_12_15
      | 16, _ => ub23_12_16
      | 17, _ => ub23_12_17
      | 18, _ => ub23_12_18
      | 19, _ => ub23_12_19
      | 20, _ => ub23_12_20
      | 21, _ => ub23_12_21
      | 22, _ => ub23_12_22
      | 23, _ => ub23_12_23
      | _ + 24, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 144 ≤ 135 + d → 1 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80, 82, 85, 87, 89] : List Nat).getD k 0) d ≤ 3 * d + 25) rfl)
    (by decide) (by decide)

theorem ub23_13_23 : Z23UB 13 23 96 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_14_23 : ZarankiewiczUpperBound 14 23 151 :=
  z33UB_of_roman_row_filtered (U_del := 143) (q := 6) (den := 2) (num := 7) (beta := 46)
    ub33_13_23 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88, 91, 94, 96] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | 18, _ => ub23_13_18
      | 19, _ => ub23_13_19
      | 20, _ => ub23_13_20
      | 21, _ => ub23_13_21
      | 22, _ => ub23_13_22
      | 23, _ => ub23_13_23
      | _ + 24, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 152 ≤ 143 + d → 2 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86, 88, 91, 94, 96] : List Nat).getD k 0) d ≤ 7 * d + 46) rfl)
    (by decide) (by decide)

theorem ub23_14_0 : Z23UB 14 0 0 :=
  z23UB_base

theorem ub23_14_1 : Z23UB 14 1 14 :=
  z23UB_base

theorem ub23_14_2 : Z23UB 14 2 28 :=
  z23UB_base

theorem ub23_14_3 : Z23UB 14 3 29 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_14_4 : Z23UB 14 4 32 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_14_5 : Z23UB 14 5 38 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_14_6 : Z23UB 14 6 44 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_14_7 : Z23UB 14 7 49 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_14_8 : Z23UB 14 8 56 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_14_9 : Z23UB 14 9 58 :=
  z23UB_of_del_row (by decide) ub23_13_9 (by decide)

theorem ub23_14_10 : Z23UB 14 10 60 :=
  z23UB_of_del_row (by decide) ub23_13_10 (by decide)

theorem ub23_14_11 : Z23UB 14 11 65 :=
  z23UB_of_del_row (by decide) ub23_13_11 (by decide)

theorem ub23_14_12 : Z23UB 14 12 68 :=
  z23UB_of_del_row (by decide) ub23_13_12 (by decide)

theorem ub23_14_13 : Z23UB 14 13 72 :=
  z23_14_13_le_72 ub23_13_13 ub23_14_12

theorem ub23_14_14 : Z23UB 14 14 76 :=
  z23UB_of_del_row (by decide) ub23_13_14 (by decide)

theorem ub23_14_15 : Z23UB 14 15 80 :=
  z23UB_of_del_row (by decide) ub23_13_15 (by decide)

theorem ub23_14_16 : Z23UB 14 16 84 :=
  z23UB_of_kst_cols (q := 5) (by decide)

theorem ub23_14_17 : Z23UB 14 17 87 :=
  z23UB_of_kst_cols (q := 5) (by decide)

theorem ub23_14_18 : Z23UB 14 18 90 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub23_14_19 : Z23UB 14 19 92 :=
  z23UB_of_del_row (by decide) ub23_13_19 (by decide)

theorem ub23_14_20 : Z23UB 14 20 94 :=
  z23UB_of_del_row (by decide) ub23_13_20 (by decide)

theorem ub33_15_20 : ZarankiewiczUpperBound 15 20 144 :=
  z33UB_of_roman_row_filtered (U_del := 136) (q := 7) (den := 4) (num := 15) (beta := 97)
    ub33_14_20 (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_14_0
      | 1, _ => ub23_14_1
      | 2, _ => ub23_14_2
      | 3, _ => ub23_14_3
      | 4, _ => ub23_14_4
      | 5, _ => ub23_14_5
      | 6, _ => ub23_14_6
      | 7, _ => ub23_14_7
      | 8, _ => ub23_14_8
      | 9, _ => ub23_14_9
      | 10, _ => ub23_14_10
      | 11, _ => ub23_14_11
      | 12, _ => ub23_14_12
      | 13, _ => ub23_14_13
      | 14, _ => ub23_14_14
      | 15, _ => ub23_14_15
      | 16, _ => ub23_14_16
      | 17, _ => ub23_14_17
      | 18, _ => ub23_14_18
      | 19, _ => ub23_14_19
      | 20, _ => ub23_14_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 145 ≤ 136 + d → 4 * (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94] : List Nat).getD k 0) d ≤ 15 * d + 97) rfl)
    (by decide) (by decide)

theorem ub33_14_0 : ZarankiewiczUpperBound 14 0 0 :=
  z33UB_base

theorem ub33_14_1 : ZarankiewiczUpperBound 14 1 14 :=
  z33UB_base

theorem ub33_14_2 : ZarankiewiczUpperBound 14 2 28 :=
  z33UB_base

theorem ub33_3_14 : ZarankiewiczUpperBound 3 14 30 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_14_3 : ZarankiewiczUpperBound 14 3 30 :=
  z33UB_symm ub33_3_14

theorem ub33_4_14 : ZarankiewiczUpperBound 4 14 36 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_14_4 : ZarankiewiczUpperBound 14 4 36 :=
  z33UB_symm ub33_4_14

theorem ub33_5_14 : ZarankiewiczUpperBound 5 14 44 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_14_5 : ZarankiewiczUpperBound 14 5 44 :=
  z33UB_symm ub33_5_14

theorem ub33_6_14 : ZarankiewiczUpperBound 6 14 50 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_14_6 : ZarankiewiczUpperBound 14 6 50 :=
  z33UB_symm ub33_6_14

theorem ub33_7_14 : ZarankiewiczUpperBound 7 14 58 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_14_7 : ZarankiewiczUpperBound 14 7 58 :=
  z33UB_symm ub33_7_14

theorem ub33_8_14 : ZarankiewiczUpperBound 8 14 65 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_14_8 : ZarankiewiczUpperBound 14 8 65 :=
  z33UB_symm ub33_8_14

theorem ub33_14_9 : ZarankiewiczUpperBound 14 9 72 :=
  z33UB_symm ub33_9_14

theorem ub33_14_10 : ZarankiewiczUpperBound 14 10 78 :=
  z33UB_symm ub33_10_14

theorem ub33_14_11 : ZarankiewiczUpperBound 14 11 85 :=
  z33UB_symm ub33_11_14

theorem ub33_12_14 : ZarankiewiczUpperBound 12 14 91 :=
  z33UB_of_roman_row_filtered (U_del := 85) (q := 6) (den := 1) (num := 4) (beta := 12)
    ub33_11_14 (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_11_0
      | 1, _ => ub23_11_1
      | 2, _ => ub23_11_2
      | 3, _ => ub23_11_3
      | 4, _ => ub23_11_4
      | 5, _ => ub23_11_5
      | 6, _ => ub23_11_6
      | 7, _ => ub23_11_7
      | 8, _ => ub23_11_8
      | 9, _ => ub23_11_9
      | 10, _ => ub23_11_10
      | 11, _ => ub23_11_11
      | 12, _ => ub23_11_12
      | 13, _ => ub23_11_13
      | 14, _ => ub23_11_14
      | _ + 15, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 92 ≤ 85 + d → 1 * (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61] : List Nat).getD k 0) d ≤ 4 * d + 12) rfl)
    (by decide) (by decide)

theorem ub33_14_12 : ZarankiewiczUpperBound 14 12 91 :=
  z33UB_symm ub33_12_14

theorem ub33_13_14 : ZarankiewiczUpperBound 13 14 98 :=
  z33UB_of_del_row (by decide) ub33_12_14 (by decide)

theorem ub33_14_13 : ZarankiewiczUpperBound 14 13 98 :=
  z33UB_symm ub33_13_14

theorem ub33_14_14 : ZarankiewiczUpperBound 14 14 105 :=
  z33UB_of_del_row (by decide) ub33_13_14 (by decide)

theorem ub33_12_15 : ZarankiewiczUpperBound 12 15 96 :=
  z33UB_of_roman_row_filtered (U_del := 90) (q := 6) (den := 1) (num := 4) (beta := 12)
    ub33_11_15 (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_11_0
      | 1, _ => ub23_11_1
      | 2, _ => ub23_11_2
      | 3, _ => ub23_11_3
      | 4, _ => ub23_11_4
      | 5, _ => ub23_11_5
      | 6, _ => ub23_11_6
      | 7, _ => ub23_11_7
      | 8, _ => ub23_11_8
      | 9, _ => ub23_11_9
      | 10, _ => ub23_11_10
      | 11, _ => ub23_11_11
      | 12, _ => ub23_11_12
      | 13, _ => ub23_11_13
      | 14, _ => ub23_11_14
      | 15, _ => ub23_11_15
      | _ + 16, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 97 ≤ 90 + d → 1 * (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65] : List Nat).getD k 0) d ≤ 4 * d + 12) rfl)
    (by decide) (by decide)

theorem ub33_13_15 : ZarankiewiczUpperBound 13 15 104 :=
  z33UB_of_del_row (by decide) ub33_12_15 (by decide)

theorem ub33_14_15 : ZarankiewiczUpperBound 14 15 112 :=
  z33UB_of_del_row (by decide) ub33_13_15 (by decide)

theorem ub23_15_0 : Z23UB 15 0 0 :=
  z23UB_base

theorem ub23_15_1 : Z23UB 15 1 15 :=
  z23UB_base

theorem ub23_15_2 : Z23UB 15 2 30 :=
  z23UB_base

theorem ub23_15_3 : Z23UB 15 3 31 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_15_4 : Z23UB 15 4 34 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_15_5 : Z23UB 15 5 40 :=
  z23UB_of_kst_rows (q := 2) (by decide)

theorem ub23_15_6 : Z23UB 15 6 46 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_15_7 : Z23UB 15 7 51 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub23_15_8 : Z23UB 15 8 58 :=
  z23UB_of_kst_rows (q := 3) (by decide)

theorem ub22_8_14 : Z22UB 8 14 35 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_14_8 : Z22UB 14 8 35 :=
  z22UB_symm ub22_8_14

theorem ub22_8_15 : Z22UB 8 15 36 :=
  z22UB_symm (z22UB_of_kst_rows (q := 2) (by decide))

theorem ub22_15_8 : Z22UB 15 8 36 :=
  z22UB_symm ub22_8_15

theorem ub23_15_9 : Z23UB 15 9 61 :=
  z23UB_of_roman_col_filtered (U_del := 58) (q := 4) (den := 2) (num := 5) (beta := 9)
    ub23_15_8 (fun k => ([0, 8, 9, 11, 14, 17, 19, 22, 24, 26, 28, 30, 32, 33, 35, 36] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub22_0_8
      | 1, _ => ub22_1_8
      | 2, _ => ub22_2_8
      | 3, _ => ub22_3_8
      | 4, _ => ub22_4_8
      | 5, _ => ub22_5_8
      | 6, _ => ub22_6_8
      | 7, _ => ub22_7_8
      | 8, _ => ub22_8_8
      | 9, _ => ub22_9_8
      | 10, _ => ub22_10_8
      | 11, _ => ub22_11_8
      | 12, _ => ub22_12_8
      | 13, _ => ub22_13_8
      | 14, _ => ub22_14_8
      | 15, _ => ub22_15_8
      | _ + 16, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun e => 62 ≤ 58 + e → 2 * (fun k => ([0, 8, 9, 11, 14, 17, 19, 22, 24, 26, 28, 30, 32, 33, 35, 36] : List Nat).getD k 0) e ≤ 5 * e + 9) rfl)
    (by decide) (by decide)

theorem ub23_15_10 : Z23UB 15 10 64 :=
  z23UB_of_del_row (by decide) ub23_14_10 (by decide)

theorem ub23_15_11 : Z23UB 15 11 68 :=
  z23_15_11_le_68 ub23_14_11

theorem ub23_15_12 : Z23UB 15 12 72 :=
  z23UB_of_del_row (by decide) ub23_14_12 (by decide)

theorem ub23_15_13 : Z23UB 15 13 77 :=
  z23UB_of_del_row (by decide) ub23_14_13 (by decide)

theorem ub23_15_14 : Z23UB 15 14 81 :=
  z23UB_of_del_row (by decide) ub23_14_14 (by decide)

theorem ub33_14_16 : ZarankiewiczUpperBound 14 16 116 :=
  z33UB_symm (z33UB_of_roman_row_filtered (U_del := 112) (q := 8) (den := 1) (num := 6) (beta := 10)
    (z33UB_symm ub33_14_15) (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_15_0
      | 1, _ => ub23_15_1
      | 2, _ => ub23_15_2
      | 3, _ => ub23_15_3
      | 4, _ => ub23_15_4
      | 5, _ => ub23_15_5
      | 6, _ => ub23_15_6
      | 7, _ => ub23_15_7
      | 8, _ => ub23_15_8
      | 9, _ => ub23_15_9
      | 10, _ => ub23_15_10
      | 11, _ => ub23_15_11
      | 12, _ => ub23_15_12
      | 13, _ => ub23_15_13
      | 14, _ => ub23_15_14
      | _ + 15, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun e => 117 ≤ 112 + e → 1 * (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81] : List Nat).getD k 0) e ≤ 6 * e + 10) rfl)
    (by decide) (by decide))

theorem ub33_12_17 : ZarankiewiczUpperBound 12 17 106 :=
  z33UB_of_del_row (by decide) ub33_11_17 (by decide)

theorem ub33_13_17 : ZarankiewiczUpperBound 13 17 114 :=
  z33UB_of_del_row (by decide) ub33_12_17 (by decide)

theorem ub33_13_0 : ZarankiewiczUpperBound 13 0 0 :=
  z33UB_base

theorem ub33_13_1 : ZarankiewiczUpperBound 13 1 13 :=
  z33UB_base

theorem ub33_13_2 : ZarankiewiczUpperBound 13 2 26 :=
  z33UB_base

theorem ub33_3_13 : ZarankiewiczUpperBound 3 13 28 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_13_3 : ZarankiewiczUpperBound 13 3 28 :=
  z33UB_symm ub33_3_13

theorem ub33_4_13 : ZarankiewiczUpperBound 4 13 34 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_13_4 : ZarankiewiczUpperBound 13 4 34 :=
  z33UB_symm ub33_4_13

theorem ub33_5_13 : ZarankiewiczUpperBound 5 13 41 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_13_5 : ZarankiewiczUpperBound 13 5 41 :=
  z33UB_symm ub33_5_13

theorem ub33_6_13 : ZarankiewiczUpperBound 6 13 48 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_13_6 : ZarankiewiczUpperBound 13 6 48 :=
  z33UB_symm ub33_6_13

theorem ub33_7_13 : ZarankiewiczUpperBound 7 13 55 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_13_7 : ZarankiewiczUpperBound 13 7 55 :=
  z33UB_symm ub33_7_13

theorem ub33_13_8 : ZarankiewiczUpperBound 13 8 62 :=
  z33UB_symm ub33_8_13

theorem ub33_13_9 : ZarankiewiczUpperBound 13 9 67 :=
  z33UB_symm ub33_9_13

theorem ub33_13_10 : ZarankiewiczUpperBound 13 10 74 :=
  z33UB_symm ub33_10_13

theorem ub33_13_11 : ZarankiewiczUpperBound 13 11 80 :=
  z33UB_symm ub33_11_13

theorem ub33_12_13 : ZarankiewiczUpperBound 12 13 86 :=
  z33UB_of_roman_row_filtered (U_del := 80) (q := 6) (den := 1) (num := 4) (beta := 12)
    ub33_11_13 (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_11_0
      | 1, _ => ub23_11_1
      | 2, _ => ub23_11_2
      | 3, _ => ub23_11_3
      | 4, _ => ub23_11_4
      | 5, _ => ub23_11_5
      | 6, _ => ub23_11_6
      | 7, _ => ub23_11_7
      | 8, _ => ub23_11_8
      | 9, _ => ub23_11_9
      | 10, _ => ub23_11_10
      | 11, _ => ub23_11_11
      | 12, _ => ub23_11_12
      | 13, _ => ub23_11_13
      | _ + 14, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 87 ≤ 80 + d → 1 * (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59] : List Nat).getD k 0) d ≤ 4 * d + 12) rfl)
    (by decide) (by decide)

theorem ub33_13_12 : ZarankiewiczUpperBound 13 12 86 :=
  z33UB_symm ub33_12_13

theorem ub33_13_13 : ZarankiewiczUpperBound 13 13 92 :=
  z33UB_of_roman_row_filtered (U_del := 86) (q := 7) (den := 1) (num := 5) (beta := 8)
    ub33_12_13 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | _ + 14, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 93 ≤ 86 + d → 1 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64] : List Nat).getD k 0) d ≤ 5 * d + 8) rfl)
    (by decide) (by decide)

theorem ub33_12_16 : ZarankiewiczUpperBound 12 16 101 :=
  z33UB_of_roman_row_filtered (U_del := 94) (q := 6) (den := 3) (num := 11) (beta := 44)
    ub33_11_16 (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_11_0
      | 1, _ => ub23_11_1
      | 2, _ => ub23_11_2
      | 3, _ => ub23_11_3
      | 4, _ => ub23_11_4
      | 5, _ => ub23_11_5
      | 6, _ => ub23_11_6
      | 7, _ => ub23_11_7
      | 8, _ => ub23_11_8
      | 9, _ => ub23_11_9
      | 10, _ => ub23_11_10
      | 11, _ => ub23_11_11
      | 12, _ => ub23_11_12
      | 13, _ => ub23_11_13
      | 14, _ => ub23_11_14
      | 15, _ => ub23_11_15
      | 16, _ => ub23_11_16
      | _ + 17, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 102 ≤ 94 + d → 3 * (fun k => ([0, 11, 22, 23, 26, 32, 36, 40, 44, 47, 50, 55, 56, 59, 61, 65, 67] : List Nat).getD k 0) d ≤ 11 * d + 44) rfl)
    (by decide) (by decide)

theorem ub33_13_16 : ZarankiewiczUpperBound 13 16 109 :=
  z33UB_of_del_row (by decide) ub33_12_16 (by decide)

theorem ub33_14_17 : ZarankiewiczUpperBound 14 17 121 :=
  z33UB_of_roman_row_split_filtered (U_del := 114) (q := 7) (den := 1) (num := 1) (beta := 45)
    ub33_13_17 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | _ + 18, hk => absurd hk (by omega))
    (fun k => ([0, 13, 26, 28, 34, 41, 48, 55, 62, 67, 74, 80, 86, 92, 98, 104, 109, 114] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_13_0
      | 1, _ => ub33_13_1
      | 2, _ => ub33_13_2
      | 3, _ => ub33_13_3
      | 4, _ => ub33_13_4
      | 5, _ => ub33_13_5
      | 6, _ => ub33_13_6
      | 7, _ => ub33_13_7
      | 8, _ => ub33_13_8
      | 9, _ => ub33_13_9
      | 10, _ => ub33_13_10
      | 11, _ => ub33_13_11
      | 12, _ => ub33_13_12
      | 13, _ => ub33_13_13
      | 14, _ => ub33_13_14
      | 15, _ => ub33_13_15
      | 16, _ => ub33_13_16
      | 17, _ => ub33_13_17
      | _ + 18, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 122 ≤ 114 + d → 122 ≤ d + (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81] : List Nat).getD k 0) d + (fun k => ([0, 13, 26, 28, 34, 41, 48, 55, 62, 67, 74, 80, 86, 92, 98, 104, 109, 114] : List Nat).getD k 0) (17 - d) → 1 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81] : List Nat).getD k 0) d ≤ 1 * d + 45) rfl)
    (by decide) (by decide)

theorem ub33_12_18 : ZarankiewiczUpperBound 12 18 111 :=
  z33UB_of_del_row (by decide) ub33_11_18 (by decide)

theorem ub33_13_18 : ZarankiewiczUpperBound 13 18 119 :=
  z33UB_of_roman_row_filtered (U_del := 111) (q := 6) (den := 1) (num := 4) (beta := 15)
    ub33_12_18 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | 14, _ => ub23_12_14
      | 15, _ => ub23_12_15
      | 16, _ => ub23_12_16
      | 17, _ => ub23_12_17
      | 18, _ => ub23_12_18
      | _ + 19, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 120 ≤ 111 + d → 1 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78] : List Nat).getD k 0) d ≤ 4 * d + 15) rfl)
    (by decide) (by decide)

theorem ub33_14_18 : ZarankiewiczUpperBound 14 18 127 :=
  z33UB_of_roman_row_filtered (U_del := 119) (q := 7) (den := 1) (num := 4) (beta := 18)
    ub33_13_18 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | 18, _ => ub23_13_18
      | _ + 19, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 128 ≤ 119 + d → 1 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84] : List Nat).getD k 0) d ≤ 4 * d + 18) rfl)
    (by decide) (by decide)

theorem ub33_12_19 : ZarankiewiczUpperBound 12 19 116 :=
  z33UB_of_del_row (by decide) ub33_11_19 (by decide)

theorem ub33_13_19 : ZarankiewiczUpperBound 13 19 124 :=
  z33UB_of_roman_row_filtered (U_del := 116) (q := 6) (den := 1) (num := 3) (beta := 25)
    ub33_12_19 (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_12_0
      | 1, _ => ub23_12_1
      | 2, _ => ub23_12_2
      | 3, _ => ub23_12_3
      | 4, _ => ub23_12_4
      | 5, _ => ub23_12_5
      | 6, _ => ub23_12_6
      | 7, _ => ub23_12_7
      | 8, _ => ub23_12_8
      | 9, _ => ub23_12_9
      | 10, _ => ub23_12_10
      | 11, _ => ub23_12_11
      | 12, _ => ub23_12_12
      | 13, _ => ub23_12_13
      | 14, _ => ub23_12_14
      | 15, _ => ub23_12_15
      | 16, _ => ub23_12_16
      | 17, _ => ub23_12_17
      | 18, _ => ub23_12_18
      | 19, _ => ub23_12_19
      | _ + 20, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 125 ≤ 116 + d → 1 * (fun k => ([0, 12, 24, 25, 28, 34, 38, 43, 48, 51, 53, 58, 60, 64, 66, 70, 73, 75, 78, 80] : List Nat).getD k 0) d ≤ 3 * d + 25) rfl)
    (by decide) (by decide)

theorem ub33_14_19 : ZarankiewiczUpperBound 14 19 132 :=
  z33UB_of_roman_row_filtered (U_del := 124) (q := 7) (den := 1) (num := 4) (beta := 18)
    ub33_13_19 (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_13_0
      | 1, _ => ub23_13_1
      | 2, _ => ub23_13_2
      | 3, _ => ub23_13_3
      | 4, _ => ub23_13_4
      | 5, _ => ub23_13_5
      | 6, _ => ub23_13_6
      | 7, _ => ub23_13_7
      | 8, _ => ub23_13_8
      | 9, _ => ub23_13_9
      | 10, _ => ub23_13_10
      | 11, _ => ub23_13_11
      | 12, _ => ub23_13_12
      | 13, _ => ub23_13_13
      | 14, _ => ub23_13_14
      | 15, _ => ub23_13_15
      | 16, _ => ub23_13_16
      | 17, _ => ub23_13_17
      | 18, _ => ub23_13_18
      | 19, _ => ub23_13_19
      | _ + 20, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 133 ≤ 124 + d → 1 * (fun k => ([0, 13, 26, 27, 30, 36, 41, 46, 52, 54, 56, 61, 64, 68, 71, 75, 79, 81, 84, 86] : List Nat).getD k 0) d ≤ 4 * d + 18) rfl)
    (by decide) (by decide)

theorem ub23_14_21 : Z23UB 14 21 98 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_15_21 : ZarankiewiczUpperBound 15 21 149 :=
  z33UB_of_roman_row_split_filtered (U_del := 141) (q := 7) (den := 2) (num := 7) (beta := 53)
    ub33_14_21 (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_14_0
      | 1, _ => ub23_14_1
      | 2, _ => ub23_14_2
      | 3, _ => ub23_14_3
      | 4, _ => ub23_14_4
      | 5, _ => ub23_14_5
      | 6, _ => ub23_14_6
      | 7, _ => ub23_14_7
      | 8, _ => ub23_14_8
      | 9, _ => ub23_14_9
      | 10, _ => ub23_14_10
      | 11, _ => ub23_14_11
      | 12, _ => ub23_14_12
      | 13, _ => ub23_14_13
      | 14, _ => ub23_14_14
      | 15, _ => ub23_14_15
      | 16, _ => ub23_14_16
      | 17, _ => ub23_14_17
      | 18, _ => ub23_14_18
      | 19, _ => ub23_14_19
      | 20, _ => ub23_14_20
      | 21, _ => ub23_14_21
      | _ + 22, hk => absurd hk (by omega))
    (fun k => ([0, 14, 28, 30, 36, 44, 50, 58, 65, 72, 78, 85, 91, 98, 105, 112, 116, 121, 127, 132, 136, 141] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_14_0
      | 1, _ => ub33_14_1
      | 2, _ => ub33_14_2
      | 3, _ => ub33_14_3
      | 4, _ => ub33_14_4
      | 5, _ => ub33_14_5
      | 6, _ => ub33_14_6
      | 7, _ => ub33_14_7
      | 8, _ => ub33_14_8
      | 9, _ => ub33_14_9
      | 10, _ => ub33_14_10
      | 11, _ => ub33_14_11
      | 12, _ => ub33_14_12
      | 13, _ => ub33_14_13
      | 14, _ => ub33_14_14
      | 15, _ => ub33_14_15
      | 16, _ => ub33_14_16
      | 17, _ => ub33_14_17
      | 18, _ => ub33_14_18
      | 19, _ => ub33_14_19
      | 20, _ => ub33_14_20
      | 21, _ => ub33_14_21
      | _ + 22, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 150 ≤ 141 + d → 150 ≤ d + (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98] : List Nat).getD k 0) d + (fun k => ([0, 14, 28, 30, 36, 44, 50, 58, 65, 72, 78, 85, 91, 98, 105, 112, 116, 121, 127, 132, 136, 141] : List Nat).getD k 0) (21 - d) → 2 * (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98] : List Nat).getD k 0) d ≤ 7 * d + 53) rfl)
    (by decide) (by decide)

theorem ub23_14_22 : Z23UB 14 22 100 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_15_22 : ZarankiewiczUpperBound 15 22 155 :=
  z33UB_of_roman_row_filtered (U_del := 146) (q := 7) (den := 1) (num := 4) (beta := 21)
    ub33_14_22 (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98, 100] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_14_0
      | 1, _ => ub23_14_1
      | 2, _ => ub23_14_2
      | 3, _ => ub23_14_3
      | 4, _ => ub23_14_4
      | 5, _ => ub23_14_5
      | 6, _ => ub23_14_6
      | 7, _ => ub23_14_7
      | 8, _ => ub23_14_8
      | 9, _ => ub23_14_9
      | 10, _ => ub23_14_10
      | 11, _ => ub23_14_11
      | 12, _ => ub23_14_12
      | 13, _ => ub23_14_13
      | 14, _ => ub23_14_14
      | 15, _ => ub23_14_15
      | 16, _ => ub23_14_16
      | 17, _ => ub23_14_17
      | 18, _ => ub23_14_18
      | 19, _ => ub23_14_19
      | 20, _ => ub23_14_20
      | 21, _ => ub23_14_21
      | 22, _ => ub23_14_22
      | _ + 23, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 156 ≤ 146 + d → 1 * (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98, 100] : List Nat).getD k 0) d ≤ 4 * d + 21) rfl)
    (by decide) (by decide)

theorem ub23_14_23 : Z23UB 14 23 103 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_15_23 : ZarankiewiczUpperBound 15 23 160 :=
  z33UB_of_roman_row_filtered (U_del := 151) (q := 7) (den := 1) (num := 4) (beta := 21)
    ub33_14_23 (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98, 100, 103] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_14_0
      | 1, _ => ub23_14_1
      | 2, _ => ub23_14_2
      | 3, _ => ub23_14_3
      | 4, _ => ub23_14_4
      | 5, _ => ub23_14_5
      | 6, _ => ub23_14_6
      | 7, _ => ub23_14_7
      | 8, _ => ub23_14_8
      | 9, _ => ub23_14_9
      | 10, _ => ub23_14_10
      | 11, _ => ub23_14_11
      | 12, _ => ub23_14_12
      | 13, _ => ub23_14_13
      | 14, _ => ub23_14_14
      | 15, _ => ub23_14_15
      | 16, _ => ub23_14_16
      | 17, _ => ub23_14_17
      | 18, _ => ub23_14_18
      | 19, _ => ub23_14_19
      | 20, _ => ub23_14_20
      | 21, _ => ub23_14_21
      | 22, _ => ub23_14_22
      | 23, _ => ub23_14_23
      | _ + 24, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 161 ≤ 151 + d → 1 * (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92, 94, 98, 100, 103] : List Nat).getD k 0) d ≤ 4 * d + 21) rfl)
    (by decide) (by decide)

theorem ub33_15_19 : ZarankiewiczUpperBound 15 19 140 :=
  z33UB_of_roman_row_filtered (U_del := 132) (q := 7) (den := 1) (num := 4) (beta := 22)
    ub33_14_19 (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_14_0
      | 1, _ => ub23_14_1
      | 2, _ => ub23_14_2
      | 3, _ => ub23_14_3
      | 4, _ => ub23_14_4
      | 5, _ => ub23_14_5
      | 6, _ => ub23_14_6
      | 7, _ => ub23_14_7
      | 8, _ => ub23_14_8
      | 9, _ => ub23_14_9
      | 10, _ => ub23_14_10
      | 11, _ => ub23_14_11
      | 12, _ => ub23_14_12
      | 13, _ => ub23_14_13
      | 14, _ => ub23_14_14
      | 15, _ => ub23_14_15
      | 16, _ => ub23_14_16
      | 17, _ => ub23_14_17
      | 18, _ => ub23_14_18
      | 19, _ => ub23_14_19
      | _ + 20, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 141 ≤ 132 + d → 1 * (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90, 92] : List Nat).getD k 0) d ≤ 4 * d + 22) rfl)
    (by decide) (by decide)

theorem ub33_15_0 : ZarankiewiczUpperBound 15 0 0 :=
  z33UB_base

theorem ub33_15_1 : ZarankiewiczUpperBound 15 1 15 :=
  z33UB_base

theorem ub33_15_2 : ZarankiewiczUpperBound 15 2 30 :=
  z33UB_base

theorem ub33_3_15 : ZarankiewiczUpperBound 3 15 32 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_15_3 : ZarankiewiczUpperBound 15 3 32 :=
  z33UB_symm ub33_3_15

theorem ub33_4_15 : ZarankiewiczUpperBound 4 15 38 :=
  z33UB_symm (z33UB_of_kst_rows (q := 2) (by decide))

theorem ub33_15_4 : ZarankiewiczUpperBound 15 4 38 :=
  z33UB_symm ub33_4_15

theorem ub33_5_15 : ZarankiewiczUpperBound 5 15 46 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_15_5 : ZarankiewiczUpperBound 15 5 46 :=
  z33UB_symm ub33_5_15

theorem ub33_6_15 : ZarankiewiczUpperBound 6 15 53 :=
  z33UB_symm (z33UB_of_kst_rows (q := 3) (by decide))

theorem ub33_15_6 : ZarankiewiczUpperBound 15 6 53 :=
  z33UB_symm ub33_6_15

theorem ub33_7_15 : ZarankiewiczUpperBound 7 15 61 :=
  z33UB_symm (z33UB_of_kst_rows (q := 4) (by decide))

theorem ub33_15_7 : ZarankiewiczUpperBound 15 7 61 :=
  z33UB_symm ub33_7_15

theorem ub33_15_8 : ZarankiewiczUpperBound 15 8 68 :=
  z33UB_symm ub33_8_15

theorem ub33_15_9 : ZarankiewiczUpperBound 15 9 75 :=
  z33UB_symm ub33_9_15

theorem ub33_15_10 : ZarankiewiczUpperBound 15 10 82 :=
  z33UB_symm ub33_10_15

theorem ub33_15_11 : ZarankiewiczUpperBound 15 11 90 :=
  z33UB_symm ub33_11_15

theorem ub33_15_12 : ZarankiewiczUpperBound 15 12 96 :=
  z33UB_symm ub33_12_15

theorem ub33_15_13 : ZarankiewiczUpperBound 15 13 104 :=
  z33UB_symm ub33_13_15

theorem ub33_15_14 : ZarankiewiczUpperBound 15 14 112 :=
  z33UB_symm ub33_14_15

theorem ub23_15_15 : Z23UB 15 15 85 :=
  z23UB_of_del_row (by decide) ub23_14_15 (by decide)

theorem ub33_15_15 : ZarankiewiczUpperBound 15 15 120 :=
  z33UB_of_del_row (by decide) ub33_14_15 (by decide)

theorem ub23_15_16 : Z23UB 15 16 90 :=
  z23UB_of_kst_cols (q := 5) (by decide)

theorem ub33_15_16 : ZarankiewiczUpperBound 15 16 124 :=
  z33UB_of_del_row (by decide) ub33_14_16 (by decide)

theorem ub23_15_17 : Z23UB 15 17 93 :=
  z23UB_of_kst_cols (q := 5) (by decide)

theorem ub33_15_17 : ZarankiewiczUpperBound 15 17 129 :=
  z33UB_of_del_row (by decide) ub33_14_17 (by decide)

theorem ub23_15_18 : Z23UB 15 18 96 :=
  z23UB_of_kst_cols (q := 5) (by decide)

theorem ub33_15_18 : ZarankiewiczUpperBound 15 18 134 :=
  z33UB_of_roman_row_split_filtered (U_del := 127) (q := 7) (den := 1) (num := 2) (beta := 40)
    ub33_14_18 (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_14_0
      | 1, _ => ub23_14_1
      | 2, _ => ub23_14_2
      | 3, _ => ub23_14_3
      | 4, _ => ub23_14_4
      | 5, _ => ub23_14_5
      | 6, _ => ub23_14_6
      | 7, _ => ub23_14_7
      | 8, _ => ub23_14_8
      | 9, _ => ub23_14_9
      | 10, _ => ub23_14_10
      | 11, _ => ub23_14_11
      | 12, _ => ub23_14_12
      | 13, _ => ub23_14_13
      | 14, _ => ub23_14_14
      | 15, _ => ub23_14_15
      | 16, _ => ub23_14_16
      | 17, _ => ub23_14_17
      | 18, _ => ub23_14_18
      | _ + 19, hk => absurd hk (by omega))
    (fun k => ([0, 14, 28, 30, 36, 44, 50, 58, 65, 72, 78, 85, 91, 98, 105, 112, 116, 121, 127] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_14_0
      | 1, _ => ub33_14_1
      | 2, _ => ub33_14_2
      | 3, _ => ub33_14_3
      | 4, _ => ub33_14_4
      | 5, _ => ub33_14_5
      | 6, _ => ub33_14_6
      | 7, _ => ub33_14_7
      | 8, _ => ub33_14_8
      | 9, _ => ub33_14_9
      | 10, _ => ub33_14_10
      | 11, _ => ub33_14_11
      | 12, _ => ub33_14_12
      | 13, _ => ub33_14_13
      | 14, _ => ub33_14_14
      | 15, _ => ub33_14_15
      | 16, _ => ub33_14_16
      | 17, _ => ub33_14_17
      | 18, _ => ub33_14_18
      | _ + 19, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 135 ≤ 127 + d → 135 ≤ d + (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90] : List Nat).getD k 0) d + (fun k => ([0, 14, 28, 30, 36, 44, 50, 58, 65, 72, 78, 85, 91, 98, 105, 112, 116, 121, 127] : List Nat).getD k 0) (18 - d) → 1 * (fun k => ([0, 14, 28, 29, 32, 38, 44, 49, 56, 58, 60, 65, 68, 72, 76, 80, 84, 87, 90] : List Nat).getD k 0) d ≤ 2 * d + 40) rfl)
    (by decide) (by decide)

theorem ub23_15_19 : Z23UB 15 19 98 :=
  z23UB_of_del_row (by decide) ub23_14_19 (by decide)

theorem ub33_16_19 : ZarankiewiczUpperBound 16 19 146 :=
  z33UB_of_roman_row_split_filtered (U_del := 140) (q := 7) (den := 3) (num := 10) (beta := 94)
    ub33_15_19 (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_15_0
      | 1, _ => ub23_15_1
      | 2, _ => ub23_15_2
      | 3, _ => ub23_15_3
      | 4, _ => ub23_15_4
      | 5, _ => ub23_15_5
      | 6, _ => ub23_15_6
      | 7, _ => ub23_15_7
      | 8, _ => ub23_15_8
      | 9, _ => ub23_15_9
      | 10, _ => ub23_15_10
      | 11, _ => ub23_15_11
      | 12, _ => ub23_15_12
      | 13, _ => ub23_15_13
      | 14, _ => ub23_15_14
      | 15, _ => ub23_15_15
      | 16, _ => ub23_15_16
      | 17, _ => ub23_15_17
      | 18, _ => ub23_15_18
      | 19, _ => ub23_15_19
      | _ + 20, hk => absurd hk (by omega))
    (fun k => ([0, 15, 30, 32, 38, 46, 53, 61, 68, 75, 82, 90, 96, 104, 112, 120, 124, 129, 134, 140] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_15_0
      | 1, _ => ub33_15_1
      | 2, _ => ub33_15_2
      | 3, _ => ub33_15_3
      | 4, _ => ub33_15_4
      | 5, _ => ub33_15_5
      | 6, _ => ub33_15_6
      | 7, _ => ub33_15_7
      | 8, _ => ub33_15_8
      | 9, _ => ub33_15_9
      | 10, _ => ub33_15_10
      | 11, _ => ub33_15_11
      | 12, _ => ub33_15_12
      | 13, _ => ub33_15_13
      | 14, _ => ub33_15_14
      | 15, _ => ub33_15_15
      | 16, _ => ub33_15_16
      | 17, _ => ub33_15_17
      | 18, _ => ub33_15_18
      | 19, _ => ub33_15_19
      | _ + 20, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 147 ≤ 140 + d → 147 ≤ d + (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98] : List Nat).getD k 0) d + (fun k => ([0, 15, 30, 32, 38, 46, 53, 61, 68, 75, 82, 90, 96, 104, 112, 120, 124, 129, 134, 140] : List Nat).getD k 0) (19 - d) → 3 * (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98] : List Nat).getD k 0) d ≤ 10 * d + 94) rfl)
    (by decide) (by decide)

theorem ub23_15_20 : Z23UB 15 20 100 :=
  z23UB_of_del_row (by decide) ub23_14_20 (by decide)

theorem ub33_16_20 : ZarankiewiczUpperBound 16 20 152 :=
  z33UB_of_roman_row_filtered (U_del := 144) (q := 7) (den := 1) (num := 5) (beta := 16)
    ub33_15_20 (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_15_0
      | 1, _ => ub23_15_1
      | 2, _ => ub23_15_2
      | 3, _ => ub23_15_3
      | 4, _ => ub23_15_4
      | 5, _ => ub23_15_5
      | 6, _ => ub23_15_6
      | 7, _ => ub23_15_7
      | 8, _ => ub23_15_8
      | 9, _ => ub23_15_9
      | 10, _ => ub23_15_10
      | 11, _ => ub23_15_11
      | 12, _ => ub23_15_12
      | 13, _ => ub23_15_13
      | 14, _ => ub23_15_14
      | 15, _ => ub23_15_15
      | 16, _ => ub23_15_16
      | 17, _ => ub23_15_17
      | 18, _ => ub23_15_18
      | 19, _ => ub23_15_19
      | 20, _ => ub23_15_20
      | _ + 21, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 153 ≤ 144 + d → 1 * (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100] : List Nat).getD k 0) d ≤ 5 * d + 16) rfl)
    (by decide) (by decide)

theorem ub23_15_21 : Z23UB 15 21 105 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_16_21 : ZarankiewiczUpperBound 16 21 157 :=
  z33UB_of_roman_row_filtered (U_del := 149) (q := 7) (den := 4) (num := 17) (beta := 91)
    ub33_15_21 (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_15_0
      | 1, _ => ub23_15_1
      | 2, _ => ub23_15_2
      | 3, _ => ub23_15_3
      | 4, _ => ub23_15_4
      | 5, _ => ub23_15_5
      | 6, _ => ub23_15_6
      | 7, _ => ub23_15_7
      | 8, _ => ub23_15_8
      | 9, _ => ub23_15_9
      | 10, _ => ub23_15_10
      | 11, _ => ub23_15_11
      | 12, _ => ub23_15_12
      | 13, _ => ub23_15_13
      | 14, _ => ub23_15_14
      | 15, _ => ub23_15_15
      | 16, _ => ub23_15_16
      | 17, _ => ub23_15_17
      | 18, _ => ub23_15_18
      | 19, _ => ub23_15_19
      | 20, _ => ub23_15_20
      | 21, _ => ub23_15_21
      | _ + 22, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 158 ≤ 149 + d → 4 * (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105] : List Nat).getD k 0) d ≤ 17 * d + 91) rfl)
    (by decide) (by decide)

theorem ub23_15_22 : Z23UB 15 22 107 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_16_22 : ZarankiewiczUpperBound 16 22 163 :=
  z33UB_of_roman_row_filtered (U_del := 155) (q := 7) (den := 3) (num := 13) (beta := 66)
    ub33_15_22 (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105, 107] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_15_0
      | 1, _ => ub23_15_1
      | 2, _ => ub23_15_2
      | 3, _ => ub23_15_3
      | 4, _ => ub23_15_4
      | 5, _ => ub23_15_5
      | 6, _ => ub23_15_6
      | 7, _ => ub23_15_7
      | 8, _ => ub23_15_8
      | 9, _ => ub23_15_9
      | 10, _ => ub23_15_10
      | 11, _ => ub23_15_11
      | 12, _ => ub23_15_12
      | 13, _ => ub23_15_13
      | 14, _ => ub23_15_14
      | 15, _ => ub23_15_15
      | 16, _ => ub23_15_16
      | 17, _ => ub23_15_17
      | 18, _ => ub23_15_18
      | 19, _ => ub23_15_19
      | 20, _ => ub23_15_20
      | 21, _ => ub23_15_21
      | 22, _ => ub23_15_22
      | _ + 23, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 164 ≤ 155 + d → 3 * (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105, 107] : List Nat).getD k 0) d ≤ 13 * d + 66) rfl)
    (by decide) (by decide)

theorem ub23_15_23 : Z23UB 15 23 110 :=
  z23UB_of_kst_cols (q := 4) (by decide)

theorem ub33_16_23 : ZarankiewiczUpperBound 16 23 168 :=
  z33UB_of_roman_row_split_filtered (U_del := 160) (q := 7) (den := 1) (num := 4) (beta := 25)
    ub33_15_23 (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105, 107, 110] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub23_15_0
      | 1, _ => ub23_15_1
      | 2, _ => ub23_15_2
      | 3, _ => ub23_15_3
      | 4, _ => ub23_15_4
      | 5, _ => ub23_15_5
      | 6, _ => ub23_15_6
      | 7, _ => ub23_15_7
      | 8, _ => ub23_15_8
      | 9, _ => ub23_15_9
      | 10, _ => ub23_15_10
      | 11, _ => ub23_15_11
      | 12, _ => ub23_15_12
      | 13, _ => ub23_15_13
      | 14, _ => ub23_15_14
      | 15, _ => ub23_15_15
      | 16, _ => ub23_15_16
      | 17, _ => ub23_15_17
      | 18, _ => ub23_15_18
      | 19, _ => ub23_15_19
      | 20, _ => ub23_15_20
      | 21, _ => ub23_15_21
      | 22, _ => ub23_15_22
      | 23, _ => ub23_15_23
      | _ + 24, hk => absurd hk (by omega))
    (fun k => ([0, 15, 30, 32, 38, 46, 53, 61, 68, 75, 82, 90, 96, 104, 112, 120, 124, 129, 134, 140, 144, 149, 155, 160] : List Nat).getD k 0)
    (fun k hk => match k, hk with
      | 0, _ => ub33_15_0
      | 1, _ => ub33_15_1
      | 2, _ => ub33_15_2
      | 3, _ => ub33_15_3
      | 4, _ => ub33_15_4
      | 5, _ => ub33_15_5
      | 6, _ => ub33_15_6
      | 7, _ => ub33_15_7
      | 8, _ => ub33_15_8
      | 9, _ => ub33_15_9
      | 10, _ => ub33_15_10
      | 11, _ => ub33_15_11
      | 12, _ => ub33_15_12
      | 13, _ => ub33_15_13
      | 14, _ => ub33_15_14
      | 15, _ => ub33_15_15
      | 16, _ => ub33_15_16
      | 17, _ => ub33_15_17
      | 18, _ => ub33_15_18
      | 19, _ => ub33_15_19
      | 20, _ => ub33_15_20
      | 21, _ => ub33_15_21
      | 22, _ => ub33_15_22
      | 23, _ => ub33_15_23
      | _ + 24, hk => absurd hk (by omega))
    (forall_le_of_checkAllBelow (P := fun d => 169 ≤ 160 + d → 169 ≤ d + (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105, 107, 110] : List Nat).getD k 0) d + (fun k => ([0, 15, 30, 32, 38, 46, 53, 61, 68, 75, 82, 90, 96, 104, 112, 120, 124, 129, 134, 140, 144, 149, 155, 160] : List Nat).getD k 0) (23 - d) → 1 * (fun k => ([0, 15, 30, 31, 34, 40, 46, 51, 58, 61, 64, 68, 72, 77, 81, 85, 90, 93, 96, 98, 100, 105, 107, 110] : List Nat).getD k 0) d ≤ 4 * d + 25) rfl)
    (by decide) (by decide)

/-! ## Public Named Theorems for All 14 New Improved Upper Bounds -/

/-- Machine-checked pure Lean 4 proof that `Z(13, 21, 3, 3) ≤ 133` (tightens literature UB `134` by `-1`). -/
theorem zarankiewicz_13_21_le_133 : ZarankiewiczUpperBound 13 21 133 := ub33_13_21

/-- Machine-checked pure Lean 4 proof that `Z(14, 20, 3, 3) ≤ 136` (tightens literature UB `137` by `-1`). -/
theorem zarankiewicz_14_20_le_136 : ZarankiewiczUpperBound 14 20 136 := ub33_14_20

/-- Machine-checked pure Lean 4 proof that `Z(14, 21, 3, 3) ≤ 141` (tightens literature UB `143` by `-2`). -/
theorem zarankiewicz_14_21_le_141 : ZarankiewiczUpperBound 14 21 141 := ub33_14_21

/-- Machine-checked pure Lean 4 proof that `Z(14, 22, 3, 3) ≤ 146` (tightens literature UB `147` by `-1`). -/
theorem zarankiewicz_14_22_le_146 : ZarankiewiczUpperBound 14 22 146 := ub33_14_22

/-- Machine-checked pure Lean 4 proof that `Z(14, 23, 3, 3) ≤ 151` (tightens literature UB `153` by `-2`). -/
theorem zarankiewicz_14_23_le_151 : ZarankiewiczUpperBound 14 23 151 := ub33_14_23

/-- Machine-checked pure Lean 4 proof that `Z(15, 20, 3, 3) ≤ 144` (tightens literature UB `146` by `-2`). -/
theorem zarankiewicz_15_20_le_144 : ZarankiewiczUpperBound 15 20 144 := ub33_15_20

/-- Machine-checked pure Lean 4 proof that `Z(15, 21, 3, 3) ≤ 149` (tightens literature UB `153` by `-4`). -/
theorem zarankiewicz_15_21_le_149 : ZarankiewiczUpperBound 15 21 149 := ub33_15_21

/-- Machine-checked pure Lean 4 proof that `Z(15, 22, 3, 3) ≤ 155` (tightens literature UB `157` by `-2`). -/
theorem zarankiewicz_15_22_le_155 : ZarankiewiczUpperBound 15 22 155 := ub33_15_22

/-- Machine-checked pure Lean 4 proof that `Z(15, 23, 3, 3) ≤ 160` (tightens literature UB `163` by `-3`). -/
theorem zarankiewicz_15_23_le_160 : ZarankiewiczUpperBound 15 23 160 := ub33_15_23

/-- Machine-checked pure Lean 4 proof that `Z(16, 19, 3, 3) ≤ 146` (tightens literature UB `147` by `-1`). -/
theorem zarankiewicz_16_19_le_146 : ZarankiewiczUpperBound 16 19 146 := ub33_16_19

/-- Machine-checked pure Lean 4 proof that `Z(16, 20, 3, 3) ≤ 152` (tightens literature UB `155` by `-3`). -/
theorem zarankiewicz_16_20_le_152 : ZarankiewiczUpperBound 16 20 152 := ub33_16_20

/-- Machine-checked pure Lean 4 proof that `Z(16, 21, 3, 3) ≤ 157` (tightens literature UB `162` by `-5`). -/
theorem zarankiewicz_16_21_le_157 : ZarankiewiczUpperBound 16 21 157 := ub33_16_21

/-- Machine-checked pure Lean 4 proof that `Z(16, 22, 3, 3) ≤ 163` (tightens literature UB `167` by `-4`). -/
theorem zarankiewicz_16_22_le_163 : ZarankiewiczUpperBound 16 22 163 := ub33_16_22

/-- Machine-checked pure Lean 4 proof that `Z(16, 23, 3, 3) ≤ 168` (tightens literature UB `173` by `-5`). -/
theorem zarankiewicz_16_23_le_168 : ZarankiewiczUpperBound 16 23 168 := ub33_16_23

end Zarankiewicz.UpperCerts

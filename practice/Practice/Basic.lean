module

import Mathlib

/-!
ビット列の走査について、判定の正しさと走査回数の上限・最悪例を証明する。
-/

public section

namespace ScanDemo

-- 問題の数学的な定義
@[expose] def HasTrue (xs : List Bool) : Prop :=
  true ∈ xs

-- 戻り値は「判定結果」と「調べた要素数」
def scan : List Bool → Bool × Nat
  | [] => (false, 0)
  | true :: _ => (true, 1)
  | false :: xs =>
      let r := scan xs
      (r.1, r.2 + 1)

#eval scan [false, false, true, false]
-- 期待される結果：(true, 3)

-- 正しさ：返り値が true ⇔ 入力に true が含まれる
theorem scan_correct (xs : List Bool) :
    (scan xs).1 = true ↔ HasTrue xs := by
  induction xs with
  | nil =>
      simp [scan, HasTrue]
  | cons b xs ih =>
      cases b <;> simp [scan, HasTrue, ih]

-- すべての入力で、走査回数は入力長以下
theorem scan_cost_le (xs : List Bool) :
    (scan xs).2 ≤ xs.length := by
  induction xs with
  | nil =>
      simp [scan]
  | cons b xs ih =>
      cases b with
      | false =>
          simpa [scan] using Nat.succ_le_succ ih
      | true =>
          simp [scan]

-- false だけの入力では、ちょうど n 回調べる
theorem scan_cost_all_false (n : Nat) :
    (scan (List.replicate n false)).2 = n := by
  induction n with
  | zero =>
      simp [scan]
  | succ n ih =>
      simp [List.replicate_succ, scan, ih]

end ScanDemo

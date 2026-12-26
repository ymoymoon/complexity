module

public import Practice.Basic
public import CslibFrontier.Computability.CostedIR.Turing
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.WordRAM.Invariance

/-!
ビット列の走査を CostedIR で表し、コンパイル後の Word-RAM 命令数と P 所属を証明する。
-/

public section

namespace ScanDemo

open Cslib Cslib.Computability.CostedIR Cslib.WordRAM
open Turing.MultiTapeTM

-- 組込みのリスト走査と比較だけを使うので、追加の型・演算・マップは空。
abbrev sorts : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }

abbrev ops : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev interp : OpsInterp sorts ops := { eval := fun o => o.elim }

private def repr (w : ℕ) : BaseRepr sorts w :=
  { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
    unique := fun {b} => b.elim }

private def opReal := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) interp repr

private def mapReal := MapOpsRealization.empty interp repr

private theorem sizeHonest : interp.SizeHonest := fun o => o.elim

private theorem lawfulOrder : LawfulMapEqFamily interp (fun _ => none) :=
  fun _ _ h => absurd h (by simp)

private theorem mapCompatible : OpsMapCompatible interp (fun _ => none) :=
  OpsMapCompatible.of_mapFree interp (fun _ => none) fun o => o.elim

private theorem mapValid : OpsMapValid interp (fun _ => none) repr :=
  OpsMapValid.of_mapFree interp (fun _ => none) repr fun o => o.elim

/-- 1 が見つかった時点で停止する走査。ステップ数は式に書かない。 -/
def scanIR : Expr ops [.list .nat] .bool :=
  .anyB .v0 (.eqN .v0 (.nat 1))

private theorem usesOrder : UsesKeyOrd (fun _ => none) scanIR :=
  ⟨trivial, ⟨trivial, trivial⟩⟩

/-- CostedIR の判定結果。入力ビットはそれぞれ 0 または 1 のワードにする。 -/
def scanIRResult (xs : List Bool) : Bool :=
  scanIR.eval interp (.cons (xs.map Bool.toNat) .nil)

/-- 元の走査と同じ真偽値を返す。 -/
theorem scanIRResult_eq_scan (xs : List Bool) : scanIRResult xs = (scan xs).1 := by
  have h : scanIRResult xs = true ↔ HasTrue xs := by
    change (xs.map Bool.toNat).any (fun x => decide (x = 1)) = true ↔ true ∈ xs
    induction xs with
    | nil => simp
    | cons b xs ih => cases b <;> simp [List.any_cons]
  have hsame := h.trans (scan_correct xs).symm
  cases hl : scanIRResult xs <;> cases hr : (scan xs).1 <;> simp [hl, hr] at hsame ⊢

private theorem scanIR_cost_le (xs : List ℕ) :
    scanIR.costAt interp (.cons xs .nil) ≤ 4 * xs.length + 2 := by
  change 1 + findCostAt (fun x : ℕ => decide (x = 1)) (fun _ => 3) xs + 1 ≤ _
  have h : findCostAt (fun x : ℕ => decide (x = 1)) (fun _ => 3) xs ≤ 4 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [findCostAt, List.length_cons]
      split <;> omega
  omega

private theorem scanIR_width (xs : List ℕ) (w : ℕ) (hw : 1 ≤ w) :
    scanIR.widthAt interp w (.cons xs .nil) = w := by
  change findWidthAt (fun x : ℕ => decide (x = 1))
    (fun w' _ => max w' (max w' (RAM.bitLength 1))) w xs = w
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [findWidthAt, ih]
    split <;> simp [show RAM.bitLength 1 = 1 from rfl, max_eq_left hw]

/-- 入力リストの構築、走査、停止を含むコンパイル後の命令数上限。 -/
def scanWordTime (n : ℕ) : ℕ :=
  19 * n + 8 + compileTimeFactor opReal mapReal * (4 * n + 2)

/-- 入力と作業領域がワード幅に収まるための条件。 -/
def scanWordFits (n w : ℕ) : Prop :=
  Nat.log 2 n + 1 ≤ w ∧ Fits w (4 * n + 1 + compileSpaceFactor opReal mapReal * (4 * n + 2))

/-- 同じ一つのコンパイル済みプログラムが、全入力を線形命令数で判定する。 -/
theorem scan_wordRAM_linear :
    UniformDecidableInTime .standard {xs : List Bool | HasTrue xs}
      (fun _ xs => xs.map Bool.toNat) (fun xs _ => scanWordTime xs.length)
      (fun xs w => scanWordFits xs.length w) := by
  refine ⟨_, compileListProgram opReal mapReal scanIR usesOrder, ?_, ?_⟩
  · intro xs w hw hi
    have h := compileListProgram_decidesInTime opReal mapReal sizeHonest lawfulOrder
      mapCompatible mapValid scanIR usesOrder
    have hc := scanIR_cost_le (xs.map Bool.toNat)
    rw [List.length_map] at hc
    rcases hw with ⟨hw, hspace⟩
    have hwidth := listInputBitWidth_map_toNat xs
    have hrun := h (xs.map Bool.toNat) w
      ⟨by rw [scanIR_width _ _ (by rw [hwidth]; omega), hwidth]; exact hw,
        hspace.of_le (by rw [List.length_map]; gcongr)⟩ hi
    have htime : 19 * (xs.map Bool.toNat).length + 7 +
        compileTimeFactor opReal mapReal * scanIR.costAt interp (.cons (xs.map Bool.toNat) .nil) +
        1 ≤ scanWordTime xs.length := by
      rw [List.length_map, scanWordTime]
      have := Nat.mul_le_mul_left (compileTimeFactor opReal mapReal) hc
      omega
    apply (hrun.mono htime).congr
    change scanIRResult xs = true ↔ HasTrue xs
    rw [scanIRResult_eq_scan]
    exact scan_correct xs
  · intro xs
    obtain ⟨w, hw, hi⟩ := InputFits.exists_width (xs.map Bool.toNat)
      (Nat.log 2 xs.length + 1 +
        (4 * xs.length + 1 + compileSpaceFactor opReal mapReal * (4 * xs.length + 2)))
    refine ⟨w, ?_, hi⟩
    unfold scanWordFits
    exact ⟨by omega, (fits_self w).of_le (by omega)⟩

/-- 多項式時間性は同じ CostedIR コンパイラの橋渡し定理から得る。 -/
theorem hasTrue_mem_P : {xs : List Bool | HasTrue xs} ∈ Cslib.Complexity.P encBits := by
  have hcost : PolyBounded (fun xs : List ℕ => (encList encNat xs).length)
      (fun xs => scanIR.costAt interp (.cons xs .nil)) :=
    PolyBounded.of_forall_le 4 1 fun xs => by
      have hlen := length_le_length_encList encNat xs
      have hc := scanIR_cost_le xs
      simp only [pow_one]
      omega
  have h := compileListProgram_turingDecider_polyTime opReal mapReal sizeHonest lawfulOrder
    mapCompatible mapValid scanIR usesOrder hcost
  exact Cslib.Complexity.mem_P.mpr ⟨scanIRResult,
    h.comp (WordRAM.computableInPolyTime_map_toNat encBits), fun xs => by
      change HasTrue xs ↔ scanIRResult xs = true
      rw [scanIRResult_eq_scan]
      exact (scan_correct xs).symm⟩

end ScanDemo

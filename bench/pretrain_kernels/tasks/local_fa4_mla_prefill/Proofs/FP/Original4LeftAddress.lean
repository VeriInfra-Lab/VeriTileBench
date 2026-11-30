import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original4Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft4 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  matrixLine rows lanes "r4_row" "r4_lane" "r4_group" 16 73728 576

def offsetLeft4 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  let line := lineLeft4 rows lanes
  matrixAdd (matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 589824) 2) 589824) (matrixScale (matrixRem (matrixQuot line 576) 128) 4608)) (matrixScale (matrixRem (matrixQuot line 73728) 8) 576)) (matrixRem (line) 576)

def addressLeft4 {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) : Nat :=
  let line := g%16*73728+i.1.val*576+i.2.1.val
  (line/589824%2)*589824 + (line/576%128)*4608 + (line/73728%8)*576 + line%576

theorem sourceLeft4 (rows cols lanes : Nat) :
    leftOriginal4 rows cols lanes =
      [.assign .bf16 [rows,lanes] "r4_left" (.alg (.load .bf16 (.region ⟨"vcat"⟩ (offsetLeft4 rows lanes)) .none .zero))] := rfl

theorem offsetLeft4_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s) :
    FP.Structural.evalOp M none (offsetLeft4 rows lanes) s = some (addressLeft4 g) := by
  have basis : FP.Structural.evalOp M none (lineLeft4 rows lanes) s =
      some (fun i=>g%16*73728+i.1.val*576+i.2.1.val) :=
    matrix_line_eval M s rows lanes "r4_row" "r4_lane" "r4_group" 16 73728 576 g axes.row axes.reduction group
  exact (eval_matrix_add M s
      (eval_matrix_add M s
      (eval_matrix_add M s
      (eval_matrix_scale M s 589824 (eval_matrix_rem M s 2 (eval_matrix_quot M s 589824 basis)))
      (eval_matrix_scale M s 4608 (eval_matrix_rem M s 128 (eval_matrix_quot M s 576 basis))))
      (eval_matrix_scale M s 576 (eval_matrix_rem M s 8 (eval_matrix_quot M s 73728 basis))))
      (eval_matrix_rem M s 576 basis))

theorem offsetLeft4_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetLeft4 rows lanes) := by
  have base : Safety.safeOp M none b s (lineLeft4 rows lanes) :=
    matrix_line_safe M b s rows lanes "r4_row" "r4_lane" "r4_group" 16 73728 576
  simp only [offsetLeft4,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft4_bounded {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) :
    addressLeft4 g i < 1179648 := by
  let line := g%16*73728+i.1.val*576+i.2.1.val
  change (line/589824%2)*589824 + (line/576%128)*4608 + (line/73728%8)*576 + line%576 < 1179648
  have h0 := Nat.mod_lt (line/589824) (show 0 < 2 by decide)
  have h1 := Nat.mod_lt (line/576) (show 0 < 128 by decide)
  have h2 := Nat.mod_lt (line/73728) (show 0 < 8 by decide)
  have h3 := Nat.mod_lt line (show 0 < 576 by decide)
  omega

def loadLeft4 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r4_left" .bf16 [rows,lanes] (fun i => (s.mem "vcat" (addressLeft4 g i)).read .bf16)

theorem traceLeft4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (b : RegionName→Nat) (capacity : 1179648 ≤ b "vcat") :
    Trace (model rest) b (leftOriginal4 rows cols lanes) s (loadLeft4 rows cols lanes s g) := by
  rw [sourceLeft4]
  have address := offsetLeft4_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetLeft4_safe _ b rows cols lanes s)
      (fun i=> (addressLeft4_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft4
#axiomsClean offsetLeft4_eval
#axiomsClean offsetLeft4_safe
#axiomsClean addressLeft4_bounded
#axiomsClean traceLeft4
end
end VeriTile.Triton.FP.FA4MLA.Prefill

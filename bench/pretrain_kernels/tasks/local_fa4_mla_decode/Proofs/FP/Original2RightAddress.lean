import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRightOrig2 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r2_lane" "r2_col" "r2_group" 32 147456 256

def offsetRightOrig2 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRightOrig2 lanes cols
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 1179648) 4) 147456) (matrixScale (matrixRem (line) 256) 576)) (matrixRem (matrixQuot line 256) 576)

def addressRightOrig2 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%32*147456+i.1.val*256+i.2.1.val
  (line/1179648%4)*147456 + (line%256)*576 + line/256%576

theorem sourceRightOrig2 (cols lanes : Nat) :
    rightOriginal2 cols lanes =
      [.assign .bf16 [lanes,cols] "r2_right" (.alg (.load .bf16 (.region ⟨"vcat_1"⟩ (offsetRightOrig2 lanes cols)) .none .zero))] := rfl

theorem offsetRightOrig2_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s) :
    FP.Structural.evalOp M none (offsetRightOrig2 lanes cols) s = some (addressRightOrig2 g) := by
  have basis : FP.Structural.evalOp M none (lineRightOrig2 lanes cols) s =
      some (fun i=>g%32*147456+i.1.val*256+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r2_lane" "r2_col" "r2_group" 32 147456 256 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 147456 (eval_matrix_rem M s 4 (eval_matrix_quot M s 1179648 basis))) (eval_matrix_scale M s 576 (eval_matrix_rem M s 256 basis))) (eval_matrix_rem M s 576 (eval_matrix_quot M s 256 basis)))

theorem offsetRightOrig2_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetRightOrig2 lanes cols) := by
  have base : Safety.safeOp M none b s (lineRightOrig2 lanes cols) :=
    matrix_line_safe M b s lanes cols "r2_lane" "r2_col" "r2_group" 32 147456 256
  simp only [offsetRightOrig2,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRightOrig2_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRightOrig2 g i < 589824 := by
  let line := g%32*147456+i.1.val*256+i.2.1.val
  change (line/1179648%4)*147456 + (line%256)*576 + line/256%576 < 589824
  have h0 := Nat.mod_lt (line/1179648) (show 0 < 4 by decide)
  have h1 := Nat.mod_lt line (show 0 < 256 by decide)
  have hOrig2 := Nat.mod_lt (line/256) (show 0 < 576 by decide)
  omega

def loadRightOrig2 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r2_right" .bf16 [lanes,cols] (fun i => (s.mem "vcat_1" (addressRightOrig2 g i)).read .bf16)

theorem traceRightOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (b : RegionName→Nat) (capacity : 589824 ≤ b "vcat_1") :
    Trace (model rest) b (rightOriginal2 cols lanes) s (loadRightOrig2 cols lanes s g) := by
  rw [sourceRightOrig2]
  have address := offsetRightOrig2_eval (model rest) cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetRightOrig2_safe _ b cols lanes s)
      (fun i=> (addressRightOrig2_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRightOrig2
#axiomsClean offsetRightOrig2_eval
#axiomsClean offsetRightOrig2_safe
#axiomsClean addressRightOrig2_bounded
#axiomsClean traceRightOrig2
end
end VeriTile.Triton.FP.FA4MLA.Decode

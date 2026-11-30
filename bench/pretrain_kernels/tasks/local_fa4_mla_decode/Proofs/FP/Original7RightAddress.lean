import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRightOrig7 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r7_lane" "r7_col" "r7_group" 32 131072 512

def offsetRightOrig7 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRightOrig7 lanes cols
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 1048576) 4) 131072) (matrixScale (matrixRem (matrixQuot line 512) 256) 512)) (matrixRem (line) 512)

def addressRightOrig7 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%32*131072+i.1.val*512+i.2.1.val
  (line/1048576%4)*131072 + (line/512%256)*512 + line%512

theorem sourceRightOrig7 (cols lanes : Nat) :
    rightOriginal7 cols lanes =
      [.assign .bf16 [lanes,cols] "r7_right" (.alg (.load .bf16 (.region ⟨"input3"⟩ (offsetRightOrig7 lanes cols)) .none .zero))] := rfl

theorem offsetRightOrig7_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s) :
    FP.Structural.evalOp M none (offsetRightOrig7 lanes cols) s = some (addressRightOrig7 g) := by
  have basis : FP.Structural.evalOp M none (lineRightOrig7 lanes cols) s =
      some (fun i=>g%32*131072+i.1.val*512+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r7_lane" "r7_col" "r7_group" 32 131072 512 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 131072 (eval_matrix_rem M s 4 (eval_matrix_quot M s 1048576 basis))) (eval_matrix_scale M s 512 (eval_matrix_rem M s 256 (eval_matrix_quot M s 512 basis)))) (eval_matrix_rem M s 512 basis))

theorem offsetRightOrig7_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetRightOrig7 lanes cols) := by
  have base : Safety.safeOp M none b s (lineRightOrig7 lanes cols) :=
    matrix_line_safe M b s lanes cols "r7_lane" "r7_col" "r7_group" 32 131072 512
  simp only [offsetRightOrig7,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRightOrig7_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRightOrig7 g i < 524288 := by
  let line := g%32*131072+i.1.val*512+i.2.1.val
  change (line/1048576%4)*131072 + (line/512%256)*512 + line%512 < 524288
  have h0 := Nat.mod_lt (line/1048576) (show 0 < 4 by decide)
  have h1 := Nat.mod_lt (line/512) (show 0 < 256 by decide)
  have h2 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadRightOrig7 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r7_right" .bf16 [lanes,cols] (fun i => (s.mem "input3" (addressRightOrig7 g i)).read .bf16)

theorem traceRightOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (b : RegionName→Nat) (capacity : 524288 ≤ b "input3") :
    Trace (model rest) b (rightOriginal7 cols lanes) s (loadRightOrig7 cols lanes s g) := by
  rw [sourceRightOrig7]
  have address := offsetRightOrig7_eval (model rest) cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetRightOrig7_safe _ b cols lanes s)
      (fun i=> (addressRightOrig7_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRightOrig7
#axiomsClean offsetRightOrig7_eval
#axiomsClean offsetRightOrig7_safe
#axiomsClean addressRightOrig7_bounded
#axiomsClean traceRightOrig7
end
end VeriTile.Triton.FP.FA4MLA.Decode

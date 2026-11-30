import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeftOrig2 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r2_row" "r2_lane" "r2_group" 32 576 576

def offsetLeftOrig2 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeftOrig2 lanes
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 4608) 4) 4608) (matrixScale (matrixRem (matrixQuot line 576) 8) 576)) (matrixRem (line) 576)

def addressLeftOrig2 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%32*576+i.1.val*576+i.2.1.val
  (line/4608%4)*4608 + (line/576%8)*576 + line%576

theorem sourceLeftOrig2 (cols lanes : Nat) :
    leftOriginal2 cols lanes =
      [.assign .bf16 [1,lanes] "r2_left" (.alg (.load .bf16 (.region ⟨"vcat"⟩ (offsetLeftOrig2 lanes)) .none .zero))] := rfl

theorem offsetLeftOrig2_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s) :
    FP.Structural.evalOp M none (offsetLeftOrig2 lanes) s = some (addressLeftOrig2 g) := by
  have basis : FP.Structural.evalOp M none (lineLeftOrig2 lanes) s =
      some (fun i=>g%32*576+i.1.val*576+i.2.1.val) :=
    singleton_line_eval M s lanes "r2_row" "r2_lane" "r2_group" 32 576 576 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 4608 (eval_matrix_rem M s 4 (eval_matrix_quot M s 4608 basis))) (eval_matrix_scale M s 576 (eval_matrix_rem M s 8 (eval_matrix_quot M s 576 basis)))) (eval_matrix_rem M s 576 basis))

theorem offsetLeftOrig2_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetLeftOrig2 lanes) := by
  have base : Safety.safeOp M none b s (lineLeftOrig2 lanes) :=
    singleton_line_safe M b s lanes "r2_row" "r2_lane" "r2_group" 32 576 576
  simp only [offsetLeftOrig2,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeftOrig2_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeftOrig2 g i < 18432 := by
  let line := g%32*576+i.1.val*576+i.2.1.val
  change (line/4608%4)*4608 + (line/576%8)*576 + line%576 < 18432
  have h0 := Nat.mod_lt (line/4608) (show 0 < 4 by decide)
  have h1 := Nat.mod_lt (line/576) (show 0 < 8 by decide)
  have hOrig2 := Nat.mod_lt line (show 0 < 576 by decide)
  omega

def loadLeftOrig2 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r2_left" .bf16 [1,lanes] (fun i => (s.mem "vcat" (addressLeftOrig2 g i)).read .bf16)

theorem traceLeftOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (b : RegionName→Nat) (capacity : 18432 ≤ b "vcat") :
    Trace (model rest) b (leftOriginal2 cols lanes) s (loadLeftOrig2 cols lanes s g) := by
  rw [sourceLeftOrig2]
  have address := offsetLeftOrig2_eval (model rest) cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetLeftOrig2_safe _ b cols lanes s)
      (fun i=> (addressLeftOrig2_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeftOrig2
#axiomsClean offsetLeftOrig2_eval
#axiomsClean offsetLeftOrig2_safe
#axiomsClean addressLeftOrig2_bounded
#axiomsClean traceLeftOrig2
end
end VeriTile.Triton.FP.FA4MLA.Decode

import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeftOrig7 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r7_row" "r7_lane" "r7_group" 32 256 256

def offsetLeftOrig7 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeftOrig7 lanes
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 2048) 4) 2048) (matrixScale (matrixRem (matrixQuot line 256) 8) 256)) (matrixRem (line) 256)

def addressLeftOrig7 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%32*256+i.1.val*256+i.2.1.val
  (line/2048%4)*2048 + (line/256%8)*256 + line%256

theorem sourceLeftOrig7 (cols lanes : Nat) :
    leftOriginal7 cols lanes =
      [.assign .bf16 [1,lanes] "r7_left" (.alg (.load .bf16 (.region ⟨"vto_copy_1"⟩ (offsetLeftOrig7 lanes)) .none .zero))] := rfl

theorem offsetLeftOrig7_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s) :
    FP.Structural.evalOp M none (offsetLeftOrig7 lanes) s = some (addressLeftOrig7 g) := by
  have basis : FP.Structural.evalOp M none (lineLeftOrig7 lanes) s =
      some (fun i=>g%32*256+i.1.val*256+i.2.1.val) :=
    singleton_line_eval M s lanes "r7_row" "r7_lane" "r7_group" 32 256 256 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 2048 (eval_matrix_rem M s 4 (eval_matrix_quot M s 2048 basis))) (eval_matrix_scale M s 256 (eval_matrix_rem M s 8 (eval_matrix_quot M s 256 basis)))) (eval_matrix_rem M s 256 basis))

theorem offsetLeftOrig7_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetLeftOrig7 lanes) := by
  have base : Safety.safeOp M none b s (lineLeftOrig7 lanes) :=
    singleton_line_safe M b s lanes "r7_row" "r7_lane" "r7_group" 32 256 256
  simp only [offsetLeftOrig7,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeftOrig7_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeftOrig7 g i < 8192 := by
  let line := g%32*256+i.1.val*256+i.2.1.val
  change (line/2048%4)*2048 + (line/256%8)*256 + line%256 < 8192
  have h0 := Nat.mod_lt (line/2048) (show 0 < 4 by decide)
  have h1 := Nat.mod_lt (line/256) (show 0 < 8 by decide)
  have h2 := Nat.mod_lt line (show 0 < 256 by decide)
  omega

def loadLeftOrig7 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r7_left" .bf16 [1,lanes] (fun i => (s.mem "vto_copy_1" (addressLeftOrig7 g i)).read .bf16)

theorem traceLeftOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (b : RegionName→Nat) (capacity : 8192 ≤ b "vto_copy_1") :
    Trace (model rest) b (leftOriginal7 cols lanes) s (loadLeftOrig7 cols lanes s g) := by
  rw [sourceLeftOrig7]
  have address := offsetLeftOrig7_eval (model rest) cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetLeftOrig7_safe _ b cols lanes s)
      (fun i=> (addressLeftOrig7_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeftOrig7
#axiomsClean offsetLeftOrig7_eval
#axiomsClean offsetLeftOrig7_safe
#axiomsClean addressLeftOrig7_bounded
#axiomsClean traceLeftOrig7
end
end VeriTile.Triton.FP.FA4MLA.Decode

import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft10 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  matrixLine rows lanes "r10_row" "r10_lane" "r10_group" 16 16384 128

def offsetLeft10 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  let line := lineLeft10 rows lanes
  matrixAdd (matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 131072) 2) 131072) (matrixScale (matrixRem (matrixQuot line 16384) 8) 16384)) (matrixScale (matrixRem (matrixQuot line 128) 128) 128)) (matrixRem (line) 128)

def addressLeft10 {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) : Nat :=
  let line := g%16*16384+i.1.val*128+i.2.1.val
  (line/131072%2)*131072 + (line/16384%8)*16384 + (line/128%128)*128 + line%128

theorem sourceLeft10 (rows cols lanes : Nat) :
    leftOriginal10 rows cols lanes =
      [.assign .bf16 [rows,lanes] "r10_left" (.alg (.load .bf16 (.region ⟨"vto_copy_1"⟩ (offsetLeft10 rows lanes)) .none .zero))] := rfl

theorem offsetLeft10_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s) :
    FP.Structural.evalOp M none (offsetLeft10 rows lanes) s = some (addressLeft10 g) := by
  have basis : FP.Structural.evalOp M none (lineLeft10 rows lanes) s =
      some (fun i=>g%16*16384+i.1.val*128+i.2.1.val) :=
    matrix_line_eval M s rows lanes "r10_row" "r10_lane" "r10_group" 16 16384 128 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 131072 (eval_matrix_rem M s 2 (eval_matrix_quot M s 131072 basis))) (eval_matrix_scale M s 16384 (eval_matrix_rem M s 8 (eval_matrix_quot M s 16384 basis)))) (eval_matrix_scale M s 128 (eval_matrix_rem M s 128 (eval_matrix_quot M s 128 basis)))) (eval_matrix_rem M s 128 basis))

theorem offsetLeft10_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetLeft10 rows lanes) := by
  have base : Safety.safeOp M none b s (lineLeft10 rows lanes) :=
    matrix_line_safe M b s rows lanes "r10_row" "r10_lane" "r10_group" 16 16384 128
  simp only [offsetLeft10,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft10_bounded {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) :
    addressLeft10 g i < 262144 := by
  let line := g%16*16384+i.1.val*128+i.2.1.val
  change (line/131072%2)*131072 + (line/16384%8)*16384 + (line/128%128)*128 + line%128 < 262144
  have h0 := Nat.mod_lt (line/131072) (show 0 < 2 by decide)
  have h1 := Nat.mod_lt (line/16384) (show 0 < 8 by decide)
  have h2 := Nat.mod_lt (line/128) (show 0 < 128 by decide)
  have h3 := Nat.mod_lt line (show 0 < 128 by decide)
  omega

def loadLeft10 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r10_left" .bf16 [rows,lanes] (fun i => (s.mem "vto_copy_1" (addressLeft10 g i)).read .bf16)

theorem traceLeft10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (b : RegionName→Nat) (capacity : 262144 ≤ b "vto_copy_1") :
    Trace (model rest) b (leftOriginal10 rows cols lanes) s (loadLeft10 rows cols lanes s g) := by
  rw [sourceLeft10]
  have address := offsetLeft10_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetLeft10_safe _ b rows cols lanes s)
      (fun i=> (addressLeft10_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft10
#axiomsClean offsetLeft10_eval
#axiomsClean offsetLeft10_safe
#axiomsClean addressLeft10_bounded
#axiomsClean traceLeft10
end
end VeriTile.Triton.FP.FA4MLA.Prefill

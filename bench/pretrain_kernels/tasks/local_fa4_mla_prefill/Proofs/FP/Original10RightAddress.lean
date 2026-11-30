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

def lineRight10 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r10_lane" "r10_col" "r10_group" 16 65536 512

def offsetRight10 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight10 lanes cols
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 524288) 2) 65536) (matrixScale (matrixRem (matrixQuot line 512) 128) 512)) (matrixRem (line) 512)

def addressRight10 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%16*65536+i.1.val*512+i.2.1.val
  (line/524288%2)*65536 + (line/512%128)*512 + line%512

theorem sourceRight10 (rows cols lanes : Nat) :
    rightOriginal10 rows cols lanes =
      [.assign .bf16 [lanes,cols] "r10_right" (.alg (.load .bf16 (.region ⟨"input3"⟩ (offsetRight10 lanes cols)) .none .zero))] := rfl

theorem offsetRight10_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s) :
    FP.Structural.evalOp M none (offsetRight10 lanes cols) s = some (addressRight10 g) := by
  have basis : FP.Structural.evalOp M none (lineRight10 lanes cols) s =
      some (fun i=>g%16*65536+i.1.val*512+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r10_lane" "r10_col" "r10_group" 16 65536 512 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 65536 (eval_matrix_rem M s 2 (eval_matrix_quot M s 524288 basis))) (eval_matrix_scale M s 512 (eval_matrix_rem M s 128 (eval_matrix_quot M s 512 basis)))) (eval_matrix_rem M s 512 basis))

theorem offsetRight10_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetRight10 lanes cols) := by
  have base : Safety.safeOp M none b s (lineRight10 lanes cols) :=
    matrix_line_safe M b s lanes cols "r10_lane" "r10_col" "r10_group" 16 65536 512
  simp only [offsetRight10,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight10_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight10 g i < 131072 := by
  let line := g%16*65536+i.1.val*512+i.2.1.val
  change (line/524288%2)*65536 + (line/512%128)*512 + line%512 < 131072
  have h0 := Nat.mod_lt (line/524288) (show 0 < 2 by decide)
  have h1 := Nat.mod_lt (line/512) (show 0 < 128 by decide)
  have h2 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadRight10 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r10_right" .bf16 [lanes,cols] (fun i => (s.mem "input3" (addressRight10 g i)).read .bf16)

theorem traceRight10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (b : RegionName→Nat) (capacity : 131072 ≤ b "input3") :
    Trace (model rest) b (rightOriginal10 rows cols lanes) s (loadRight10 rows cols lanes s g) := by
  rw [sourceRight10]
  have address := offsetRight10_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetRight10_safe _ b rows cols lanes s)
      (fun i=> (addressRight10_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight10
#axiomsClean offsetRight10_eval
#axiomsClean offsetRight10_safe
#axiomsClean addressRight10_bounded
#axiomsClean traceRight10
end
end VeriTile.Triton.FP.FA4MLA.Prefill

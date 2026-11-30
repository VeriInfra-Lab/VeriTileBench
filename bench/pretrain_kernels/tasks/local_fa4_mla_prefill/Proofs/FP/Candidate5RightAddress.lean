import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate5Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight5 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r5_lane" "r5_col" "r5_group" 8 65536 128

def offsetRight5 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight5 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 128) 512) (matrixRem (matrixQuot line 128) 512)

def addressRight5 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*65536+i.1.val*128+i.2.1.val
  (line%128)*512 + line/128%512

theorem sourceRight5 (rows cols lanes : Nat) :
    rightCandidate5 rows cols lanes =
      [.assign .real [lanes,cols] "r5_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_3"⟩ (offsetRight5 lanes cols)) .none .zero))] := rfl

theorem offsetRight5_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate5 rows cols lanes s) (group : GroupCandidate5 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight5 lanes cols) s = some (addressRight5 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight5 lanes cols) s =
      some (fun i=>g%8*65536+i.1.val*128+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r5_lane" "r5_col" "r5_group" 8 65536 128 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 128 basis)) (eval_matrix_rem M s 512 (eval_matrix_quot M s 128 basis)))

theorem offsetRight5_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight5 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight5 lanes cols) :=
    matrix_line_safe M b s lanes cols "r5_lane" "r5_col" "r5_group" 8 65536 128
  simp only [offsetRight5,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight5_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight5 g i < 65536 := by
  let line := g%8*65536+i.1.val*128+i.2.1.val
  change (line%128)*512 + line/128%512 < 65536
  have h0 := Nat.mod_lt line (show 0 < 128 by decide)
  have h1 := Nat.mod_lt (line/128) (show 0 < 512 by decide)
  omega

def loadRight5 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r5_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_3" (addressRight5 g i)).read .real)

theorem traceRight5 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate5 rows cols lanes s) (group : GroupCandidate5 g s)
    (b : RegionName→Nat) (capacity : 65536 ≤ b "candidate_vto_copy_3") :
    Trace (model rest) b (rightCandidate5 rows cols lanes) s (loadRight5 rows cols lanes s g) := by
  rw [sourceRight5]
  have address := offsetRight5_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight5_safe _ b rows cols lanes s)
      (fun i=> (addressRight5_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight5
#axiomsClean offsetRight5_eval
#axiomsClean offsetRight5_safe
#axiomsClean addressRight5_bounded
#axiomsClean traceRight5
end
end VeriTile.Triton.FP.FA4MLA.Prefill

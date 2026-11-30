import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight50 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r50_lane" "r50_col" "r50_group" 8 131072 256

def offsetRight50 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight50 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 256) 512) (matrixRem (matrixQuot line 256) 512)

def addressRight50 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*131072+i.1.val*256+i.2.1.val
  (line%256)*512 + line/256%512

theorem sourceRight50 (cols lanes : Nat) :
    rightCandidate50 cols lanes =
      [.assign .real [lanes,cols] "r50_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_18"⟩ (offsetRight50 lanes cols)) .none .zero))] := rfl

theorem offsetRight50_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate50 cols lanes s) (group : GroupCandidate50 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight50 lanes cols) s = some (addressRight50 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight50 lanes cols) s =
      some (fun i=>g%8*131072+i.1.val*256+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r50_lane" "r50_col" "r50_group" 8 131072 256 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 256 basis)) (eval_matrix_rem M s 512 (eval_matrix_quot M s 256 basis)))

theorem offsetRight50_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight50 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight50 lanes cols) :=
    matrix_line_safe M b s lanes cols "r50_lane" "r50_col" "r50_group" 8 131072 256
  simp only [offsetRight50,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight50_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight50 g i < 131072 := by
  let line := g%8*131072+i.1.val*256+i.2.1.val
  change (line%256)*512 + line/256%512 < 131072
  have h0 := Nat.mod_lt line (show 0 < 256 by decide)
  have h1 := Nat.mod_lt (line/256) (show 0 < 512 by decide)
  omega

def loadRight50 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r50_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_18" (addressRight50 g i)).read .real)

theorem traceRight50 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate50 cols lanes s) (group : GroupCandidate50 g s)
    (b : RegionName→Nat) (capacity : 131072 ≤ b "candidate_vto_copy_18") :
    Trace (model rest) b (rightCandidate50 cols lanes) s (loadRight50 cols lanes s g) := by
  rw [sourceRight50]
  have address := offsetRight50_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight50_safe _ b cols lanes s)
      (fun i=> (addressRight50_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight50
#axiomsClean offsetRight50_eval
#axiomsClean offsetRight50_safe
#axiomsClean addressRight50_bounded
#axiomsClean traceRight50
end
end VeriTile.Triton.FP.FA4MLA.Decode

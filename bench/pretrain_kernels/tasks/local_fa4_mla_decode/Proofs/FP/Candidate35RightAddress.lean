import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate35Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight35 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r35_lane" "r35_col" "r35_group" 8 131072 256

def offsetRight35 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight35 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 256) 512) (matrixRem (matrixQuot line 256) 512)

def addressRight35 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*131072+i.1.val*256+i.2.1.val
  (line%256)*512 + line/256%512

theorem sourceRight35 (cols lanes : Nat) :
    rightCandidate35 cols lanes =
      [.assign .real [lanes,cols] "r35_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_13"⟩ (offsetRight35 lanes cols)) .none .zero))] := rfl

theorem offsetRight35_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight35 lanes cols) s = some (addressRight35 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight35 lanes cols) s =
      some (fun i=>g%8*131072+i.1.val*256+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r35_lane" "r35_col" "r35_group" 8 131072 256 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 256 basis)) (eval_matrix_rem M s 512 (eval_matrix_quot M s 256 basis)))

theorem offsetRight35_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight35 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight35 lanes cols) :=
    matrix_line_safe M b s lanes cols "r35_lane" "r35_col" "r35_group" 8 131072 256
  simp only [offsetRight35,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight35_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight35 g i < 131072 := by
  let line := g%8*131072+i.1.val*256+i.2.1.val
  change (line%256)*512 + line/256%512 < 131072
  have h0 := Nat.mod_lt line (show 0 < 256 by decide)
  have h1 := Nat.mod_lt (line/256) (show 0 < 512 by decide)
  omega

def loadRight35 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r35_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_13" (addressRight35 g i)).read .real)

theorem traceRight35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (b : RegionName→Nat) (capacity : 131072 ≤ b "candidate_vto_copy_13") :
    Trace (model rest) b (rightCandidate35 cols lanes) s (loadRight35 cols lanes s g) := by
  rw [sourceRight35]
  have address := offsetRight35_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight35_safe _ b cols lanes s)
      (fun i=> (addressRight35_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight35
#axiomsClean offsetRight35_eval
#axiomsClean offsetRight35_safe
#axiomsClean addressRight35_bounded
#axiomsClean traceRight35
end
end VeriTile.Triton.FP.FA4MLA.Decode

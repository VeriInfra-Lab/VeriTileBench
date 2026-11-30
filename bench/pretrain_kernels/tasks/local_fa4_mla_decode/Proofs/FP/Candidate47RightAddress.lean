import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight47 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r47_lane" "r47_col" "r47_group" 8 16384 256

def offsetRight47 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight47 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 256) 64) (matrixRem (matrixQuot line 256) 64)

def addressRight47 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*16384+i.1.val*256+i.2.1.val
  (line%256)*64 + line/256%64

theorem sourceRight47 (cols lanes : Nat) :
    rightCandidate47 cols lanes =
      [.assign .real [lanes,cols] "r47_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_16"⟩ (offsetRight47 lanes cols)) .none .zero))] := rfl

theorem offsetRight47_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate47 cols lanes s) (group : GroupCandidate47 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight47 lanes cols) s = some (addressRight47 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight47 lanes cols) s =
      some (fun i=>g%8*16384+i.1.val*256+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r47_lane" "r47_col" "r47_group" 8 16384 256 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 64 (eval_matrix_rem M s 256 basis)) (eval_matrix_rem M s 64 (eval_matrix_quot M s 256 basis)))

theorem offsetRight47_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight47 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight47 lanes cols) :=
    matrix_line_safe M b s lanes cols "r47_lane" "r47_col" "r47_group" 8 16384 256
  simp only [offsetRight47,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight47_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight47 g i < 16384 := by
  let line := g%8*16384+i.1.val*256+i.2.1.val
  change (line%256)*64 + line/256%64 < 16384
  have h0 := Nat.mod_lt line (show 0 < 256 by decide)
  have h1 := Nat.mod_lt (line/256) (show 0 < 64 by decide)
  omega

def loadRight47 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r47_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_16" (addressRight47 g i)).read .real)

theorem traceRight47 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate47 cols lanes s) (group : GroupCandidate47 g s)
    (b : RegionName→Nat) (capacity : 16384 ≤ b "candidate_vto_copy_16") :
    Trace (model rest) b (rightCandidate47 cols lanes) s (loadRight47 cols lanes s g) := by
  rw [sourceRight47]
  have address := offsetRight47_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight47_safe _ b cols lanes s)
      (fun i=> (addressRight47_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight47
#axiomsClean offsetRight47_eval
#axiomsClean offsetRight47_safe
#axiomsClean addressRight47_bounded
#axiomsClean traceRight47
end
end VeriTile.Triton.FP.FA4MLA.Decode

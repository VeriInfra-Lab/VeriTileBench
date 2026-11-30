import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate32Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight32 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r32_lane" "r32_col" "r32_group" 8 16384 256

def offsetRight32 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight32 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 256) 64) (matrixRem (matrixQuot line 256) 64)

def addressRight32 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*16384+i.1.val*256+i.2.1.val
  (line%256)*64 + line/256%64

theorem sourceRight32 (cols lanes : Nat) :
    rightCandidate32 cols lanes =
      [.assign .real [lanes,cols] "r32_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_11"⟩ (offsetRight32 lanes cols)) .none .zero))] := rfl

theorem offsetRight32_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate32 cols lanes s) (group : GroupCandidate32 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight32 lanes cols) s = some (addressRight32 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight32 lanes cols) s =
      some (fun i=>g%8*16384+i.1.val*256+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r32_lane" "r32_col" "r32_group" 8 16384 256 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 64 (eval_matrix_rem M s 256 basis)) (eval_matrix_rem M s 64 (eval_matrix_quot M s 256 basis)))

theorem offsetRight32_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight32 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight32 lanes cols) :=
    matrix_line_safe M b s lanes cols "r32_lane" "r32_col" "r32_group" 8 16384 256
  simp only [offsetRight32,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight32_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight32 g i < 16384 := by
  let line := g%8*16384+i.1.val*256+i.2.1.val
  change (line%256)*64 + line/256%64 < 16384
  have h0 := Nat.mod_lt line (show 0 < 256 by decide)
  have h1 := Nat.mod_lt (line/256) (show 0 < 64 by decide)
  omega

def loadRight32 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r32_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_11" (addressRight32 g i)).read .real)

theorem traceRight32 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate32 cols lanes s) (group : GroupCandidate32 g s)
    (b : RegionName→Nat) (capacity : 16384 ≤ b "candidate_vto_copy_11") :
    Trace (model rest) b (rightCandidate32 cols lanes) s (loadRight32 cols lanes s g) := by
  rw [sourceRight32]
  have address := offsetRight32_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight32_safe _ b cols lanes s)
      (fun i=> (addressRight32_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight32
#axiomsClean offsetRight32_eval
#axiomsClean offsetRight32_safe
#axiomsClean addressRight32_bounded
#axiomsClean traceRight32
end
end VeriTile.Triton.FP.FA4MLA.Decode

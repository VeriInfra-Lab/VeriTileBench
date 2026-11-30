import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate20Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight20 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r20_lane" "r20_col" "r20_group" 8 65536 128

def offsetRight20 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight20 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 128) 512) (matrixRem (matrixQuot line 128) 512)

def addressRight20 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*65536+i.1.val*128+i.2.1.val
  (line%128)*512 + line/128%512

theorem sourceRight20 (rows cols lanes : Nat) :
    rightCandidate20 rows cols lanes =
      [.assign .real [lanes,cols] "r20_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_8"⟩ (offsetRight20 lanes cols)) .none .zero))] := rfl

theorem offsetRight20_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate20 rows cols lanes s) (group : GroupCandidate20 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight20 lanes cols) s = some (addressRight20 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight20 lanes cols) s =
      some (fun i=>g%8*65536+i.1.val*128+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r20_lane" "r20_col" "r20_group" 8 65536 128 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 128 basis)) (eval_matrix_rem M s 512 (eval_matrix_quot M s 128 basis)))

theorem offsetRight20_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight20 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight20 lanes cols) :=
    matrix_line_safe M b s lanes cols "r20_lane" "r20_col" "r20_group" 8 65536 128
  simp only [offsetRight20,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight20_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight20 g i < 65536 := by
  let line := g%8*65536+i.1.val*128+i.2.1.val
  change (line%128)*512 + line/128%512 < 65536
  have h0 := Nat.mod_lt line (show 0 < 128 by decide)
  have h1 := Nat.mod_lt (line/128) (show 0 < 512 by decide)
  omega

def loadRight20 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r20_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_8" (addressRight20 g i)).read .real)

theorem traceRight20 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate20 rows cols lanes s) (group : GroupCandidate20 g s)
    (b : RegionName→Nat) (capacity : 65536 ≤ b "candidate_vto_copy_8") :
    Trace (model rest) b (rightCandidate20 rows cols lanes) s (loadRight20 rows cols lanes s g) := by
  rw [sourceRight20]
  have address := offsetRight20_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight20_safe _ b rows cols lanes s)
      (fun i=> (addressRight20_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight20
#axiomsClean offsetRight20_eval
#axiomsClean offsetRight20_safe
#axiomsClean addressRight20_bounded
#axiomsClean traceRight20
end
end VeriTile.Triton.FP.FA4MLA.Prefill

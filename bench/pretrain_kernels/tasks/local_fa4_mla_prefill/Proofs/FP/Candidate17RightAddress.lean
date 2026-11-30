import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate17Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight17 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r17_lane" "r17_col" "r17_group" 8 8192 128

def offsetRight17 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight17 lanes cols
  matrixAdd (matrixScale (matrixRem (line) 128) 64) (matrixRem (matrixQuot line 128) 64)

def addressRight17 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%8*8192+i.1.val*128+i.2.1.val
  (line%128)*64 + line/128%64

theorem sourceRight17 (rows cols lanes : Nat) :
    rightCandidate17 rows cols lanes =
      [.assign .real [lanes,cols] "r17_right" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_6"⟩ (offsetRight17 lanes cols)) .none .zero))] := rfl

theorem offsetRight17_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetRight17 lanes cols) s = some (addressRight17 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineRight17 lanes cols) s =
      some (fun i=>g%8*8192+i.1.val*128+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r17_lane" "r17_col" "r17_group" 8 8192 128 g axes.reduction axes.col group
  exact (eval_matrix_add M s (eval_matrix_scale M s 64 (eval_matrix_rem M s 128 basis)) (eval_matrix_rem M s 64 (eval_matrix_quot M s 128 basis)))

theorem offsetRight17_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetRight17 lanes cols) := by
  have base : Safety.safeOp M (some .fp32) b s (lineRight17 lanes cols) :=
    matrix_line_safe M b s lanes cols "r17_lane" "r17_col" "r17_group" 8 8192 128
  simp only [offsetRight17,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight17_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight17 g i < 8192 := by
  let line := g%8*8192+i.1.val*128+i.2.1.val
  change (line%128)*64 + line/128%64 < 8192
  have h0 := Nat.mod_lt line (show 0 < 128 by decide)
  have h1 := Nat.mod_lt (line/128) (show 0 < 64 by decide)
  omega

def loadRight17 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r17_right" .real [lanes,cols] (fun i => (s.mem "candidate_vto_copy_6" (addressRight17 g i)).read .real)

theorem traceRight17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (b : RegionName→Nat) (capacity : 8192 ≤ b "candidate_vto_copy_6") :
    Trace (model rest) b (rightCandidate17 rows cols lanes) s (loadRight17 rows cols lanes s g) := by
  rw [sourceRight17]
  have address := offsetRight17_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetRight17_safe _ b rows cols lanes s)
      (fun i=> (addressRight17_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight17
#axiomsClean offsetRight17_eval
#axiomsClean offsetRight17_safe
#axiomsClean addressRight17_bounded
#axiomsClean traceRight17
end
end VeriTile.Triton.FP.FA4MLA.Prefill

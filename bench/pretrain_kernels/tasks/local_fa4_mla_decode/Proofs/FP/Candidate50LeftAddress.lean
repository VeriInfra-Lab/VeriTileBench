import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft50 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r50_row" "r50_lane" "r50_group" 8 512 512

def offsetLeft50 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeft50 lanes
  matrixAdd (matrixScale (matrixRem (matrixQuot line 512) 8) 512) (matrixRem (line) 512)

def addressLeft50 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%8*512+i.1.val*512+i.2.1.val
  (line/512%8)*512 + line%512

theorem sourceLeft50 (cols lanes : Nat) :
    leftCandidate50 cols lanes =
      [.assign .real [1,lanes] "r50_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_17"⟩ (offsetLeft50 lanes)) .none .zero))] := rfl

theorem offsetLeft50_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate50 cols lanes s) (group : GroupCandidate50 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft50 lanes) s = some (addressLeft50 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft50 lanes) s =
      some (fun i=>g%8*512+i.1.val*512+i.2.1.val) :=
    singleton_line_eval M s lanes "r50_row" "r50_lane" "r50_group" 8 512 512 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 8 (eval_matrix_quot M s 512 basis))) (eval_matrix_rem M s 512 basis))

theorem offsetLeft50_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft50 lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft50 lanes) :=
    singleton_line_safe M b s lanes "r50_row" "r50_lane" "r50_group" 8 512 512
  simp only [offsetLeft50,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft50_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeft50 g i < 4096 := by
  let line := g%8*512+i.1.val*512+i.2.1.val
  change (line/512%8)*512 + line%512 < 4096
  have h0 := Nat.mod_lt (line/512) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadLeft50 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r50_left" .real [1,lanes] (fun i => (s.mem "candidate_vto_copy_17" (addressLeft50 g i)).read .real)

theorem traceLeft50 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate50 cols lanes s) (group : GroupCandidate50 g s)
    (b : RegionName→Nat) (capacity : 4096 ≤ b "candidate_vto_copy_17") :
    Trace (model rest) b (leftCandidate50 cols lanes) s (loadLeft50 cols lanes s g) := by
  rw [sourceLeft50]
  have address := offsetLeft50_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft50_safe _ b cols lanes s)
      (fun i=> (addressLeft50_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft50
#axiomsClean offsetLeft50_eval
#axiomsClean offsetLeft50_safe
#axiomsClean addressLeft50_bounded
#axiomsClean traceLeft50
end
end VeriTile.Triton.FP.FA4MLA.Decode

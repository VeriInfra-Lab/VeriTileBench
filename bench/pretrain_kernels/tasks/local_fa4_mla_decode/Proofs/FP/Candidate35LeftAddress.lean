import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate35Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft35 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r35_row" "r35_lane" "r35_group" 8 512 512

def offsetLeft35 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeft35 lanes
  matrixAdd (matrixScale (matrixRem (matrixQuot line 512) 8) 512) (matrixRem (line) 512)

def addressLeft35 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%8*512+i.1.val*512+i.2.1.val
  (line/512%8)*512 + line%512

theorem sourceLeft35 (cols lanes : Nat) :
    leftCandidate35 cols lanes =
      [.assign .real [1,lanes] "r35_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_12"⟩ (offsetLeft35 lanes)) .none .zero))] := rfl

theorem offsetLeft35_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft35 lanes) s = some (addressLeft35 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft35 lanes) s =
      some (fun i=>g%8*512+i.1.val*512+i.2.1.val) :=
    singleton_line_eval M s lanes "r35_row" "r35_lane" "r35_group" 8 512 512 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 8 (eval_matrix_quot M s 512 basis))) (eval_matrix_rem M s 512 basis))

theorem offsetLeft35_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft35 lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft35 lanes) :=
    singleton_line_safe M b s lanes "r35_row" "r35_lane" "r35_group" 8 512 512
  simp only [offsetLeft35,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft35_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeft35 g i < 4096 := by
  let line := g%8*512+i.1.val*512+i.2.1.val
  change (line/512%8)*512 + line%512 < 4096
  have h0 := Nat.mod_lt (line/512) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadLeft35 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r35_left" .real [1,lanes] (fun i => (s.mem "candidate_vto_copy_12" (addressLeft35 g i)).read .real)

theorem traceLeft35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (b : RegionName→Nat) (capacity : 4096 ≤ b "candidate_vto_copy_12") :
    Trace (model rest) b (leftCandidate35 cols lanes) s (loadLeft35 cols lanes s g) := by
  rw [sourceLeft35]
  have address := offsetLeft35_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft35_safe _ b cols lanes s)
      (fun i=> (addressLeft35_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft35
#axiomsClean offsetLeft35_eval
#axiomsClean offsetLeft35_safe
#axiomsClean addressLeft35_bounded
#axiomsClean traceLeft35
end
end VeriTile.Triton.FP.FA4MLA.Decode

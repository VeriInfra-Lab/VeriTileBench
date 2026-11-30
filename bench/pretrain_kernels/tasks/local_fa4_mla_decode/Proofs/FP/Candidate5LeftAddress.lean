import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate5Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft5 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r5_row" "r5_lane" "r5_group" 8 512 512

def offsetLeft5 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeft5 lanes
  matrixAdd (matrixScale (matrixRem (matrixQuot line 512) 8) 512) (matrixRem (line) 512)

def addressLeft5 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%8*512+i.1.val*512+i.2.1.val
  (line/512%8)*512 + line%512

theorem sourceLeft5 (cols lanes : Nat) :
    leftCandidate5 cols lanes =
      [.assign .real [1,lanes] "r5_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_2"⟩ (offsetLeft5 lanes)) .none .zero))] := rfl

theorem offsetLeft5_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate5 cols lanes s) (group : GroupCandidate5 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft5 lanes) s = some (addressLeft5 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft5 lanes) s =
      some (fun i=>g%8*512+i.1.val*512+i.2.1.val) :=
    singleton_line_eval M s lanes "r5_row" "r5_lane" "r5_group" 8 512 512 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_scale M s 512 (eval_matrix_rem M s 8 (eval_matrix_quot M s 512 basis))) (eval_matrix_rem M s 512 basis))

theorem offsetLeft5_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft5 lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft5 lanes) :=
    singleton_line_safe M b s lanes "r5_row" "r5_lane" "r5_group" 8 512 512
  simp only [offsetLeft5,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft5_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeft5 g i < 4096 := by
  let line := g%8*512+i.1.val*512+i.2.1.val
  change (line/512%8)*512 + line%512 < 4096
  have h0 := Nat.mod_lt (line/512) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadLeft5 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r5_left" .real [1,lanes] (fun i => (s.mem "candidate_vto_copy_2" (addressLeft5 g i)).read .real)

theorem traceLeft5 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate5 cols lanes s) (group : GroupCandidate5 g s)
    (b : RegionName→Nat) (capacity : 4096 ≤ b "candidate_vto_copy_2") :
    Trace (model rest) b (leftCandidate5 cols lanes) s (loadLeft5 cols lanes s g) := by
  rw [sourceLeft5]
  have address := offsetLeft5_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft5_safe _ b cols lanes s)
      (fun i=> (addressLeft5_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft5
#axiomsClean offsetLeft5_eval
#axiomsClean offsetLeft5_safe
#axiomsClean addressLeft5_bounded
#axiomsClean traceLeft5
end
end VeriTile.Triton.FP.FA4MLA.Decode

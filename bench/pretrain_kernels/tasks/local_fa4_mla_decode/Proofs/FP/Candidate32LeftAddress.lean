import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate32Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft32 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r32_row" "r32_lane" "r32_group" 8 64 64

def offsetLeft32 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeft32 lanes
  matrixAdd (matrixScale (matrixRem (matrixQuot line 64) 8) 64) (matrixRem (line) 64)

def addressLeft32 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%8*64+i.1.val*64+i.2.1.val
  (line/64%8)*64 + line%64

theorem sourceLeft32 (cols lanes : Nat) :
    leftCandidate32 cols lanes =
      [.assign .real [1,lanes] "r32_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_10"⟩ (offsetLeft32 lanes)) .none .zero))] := rfl

theorem offsetLeft32_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate32 cols lanes s) (group : GroupCandidate32 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft32 lanes) s = some (addressLeft32 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft32 lanes) s =
      some (fun i=>g%8*64+i.1.val*64+i.2.1.val) :=
    singleton_line_eval M s lanes "r32_row" "r32_lane" "r32_group" 8 64 64 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_scale M s 64 (eval_matrix_rem M s 8 (eval_matrix_quot M s 64 basis))) (eval_matrix_rem M s 64 basis))

theorem offsetLeft32_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft32 lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft32 lanes) :=
    singleton_line_safe M b s lanes "r32_row" "r32_lane" "r32_group" 8 64 64
  simp only [offsetLeft32,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft32_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeft32 g i < 512 := by
  let line := g%8*64+i.1.val*64+i.2.1.val
  change (line/64%8)*64 + line%64 < 512
  have h0 := Nat.mod_lt (line/64) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt line (show 0 < 64 by decide)
  omega

def loadLeft32 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r32_left" .real [1,lanes] (fun i => (s.mem "candidate_vto_copy_10" (addressLeft32 g i)).read .real)

theorem traceLeft32 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate32 cols lanes s) (group : GroupCandidate32 g s)
    (b : RegionName→Nat) (capacity : 512 ≤ b "candidate_vto_copy_10") :
    Trace (model rest) b (leftCandidate32 cols lanes) s (loadLeft32 cols lanes s g) := by
  rw [sourceLeft32]
  have address := offsetLeft32_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft32_safe _ b cols lanes s)
      (fun i=> (addressLeft32_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft32
#axiomsClean offsetLeft32_eval
#axiomsClean offsetLeft32_safe
#axiomsClean addressLeft32_bounded
#axiomsClean traceLeft32
end
end VeriTile.Triton.FP.FA4MLA.Decode

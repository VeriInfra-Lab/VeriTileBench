import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SingletonLine

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft47 (lanes : Nat) : Op .nat [1,lanes] :=
  singletonLine lanes "r47_row" "r47_lane" "r47_group" 8 64 64

def offsetLeft47 (lanes : Nat) : Op .nat [1,lanes] :=
  let line := lineLeft47 lanes
  matrixAdd (matrixScale (matrixRem (matrixQuot line 64) 8) 64) (matrixRem (line) 64)

def addressLeft47 {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) : Nat :=
  let line := g%8*64+i.1.val*64+i.2.1.val
  (line/64%8)*64 + line%64

theorem sourceLeft47 (cols lanes : Nat) :
    leftCandidate47 cols lanes =
      [.assign .real [1,lanes] "r47_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_15"⟩ (offsetLeft47 lanes)) .none .zero))] := rfl

theorem offsetLeft47_eval (M : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate47 cols lanes s) (group : GroupCandidate47 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft47 lanes) s = some (addressLeft47 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft47 lanes) s =
      some (fun i=>g%8*64+i.1.val*64+i.2.1.val) :=
    singleton_line_eval M s lanes "r47_row" "r47_lane" "r47_group" 8 64 64 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_scale M s 64 (eval_matrix_rem M s 8 (eval_matrix_quot M s 64 basis))) (eval_matrix_rem M s 64 basis))

theorem offsetLeft47_safe (M : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft47 lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft47 lanes) :=
    singleton_line_safe M b s lanes "r47_row" "r47_lane" "r47_group" 8 64 64
  simp only [offsetLeft47,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft47_bounded {lanes : Nat} (g : Nat) (i : TileIndex [1,lanes]) :
    addressLeft47 g i < 512 := by
  let line := g%8*64+i.1.val*64+i.2.1.val
  change (line/64%8)*64 + line%64 < 512
  have h0 := Nat.mod_lt (line/64) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt line (show 0 < 64 by decide)
  omega

def loadLeft47 (cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r47_left" .real [1,lanes] (fun i => (s.mem "candidate_vto_copy_15" (addressLeft47 g i)).read .real)

theorem traceLeft47 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate47 cols lanes s) (group : GroupCandidate47 g s)
    (b : RegionName→Nat) (capacity : 512 ≤ b "candidate_vto_copy_15") :
    Trace (model rest) b (leftCandidate47 cols lanes) s (loadLeft47 cols lanes s g) := by
  rw [sourceLeft47]
  have address := offsetLeft47_eval (model rest) cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft47_safe _ b cols lanes s)
      (fun i=> (addressLeft47_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft47
#axiomsClean offsetLeft47_eval
#axiomsClean offsetLeft47_safe
#axiomsClean addressLeft47_bounded
#axiomsClean traceLeft47
end
end VeriTile.Triton.FP.FA4MLA.Decode

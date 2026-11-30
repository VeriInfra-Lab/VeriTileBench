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

def lineLeft17 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  matrixLine rows lanes "r17_row" "r17_lane" "r17_group" 8 8192 64

def offsetLeft17 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  let line := lineLeft17 rows lanes
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 8192) 8) 8192) (matrixScale (matrixRem (matrixQuot line 64) 128) 64)) (matrixRem (line) 64)

def addressLeft17 {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) : Nat :=
  let line := g%8*8192+i.1.val*64+i.2.1.val
  (line/8192%8)*8192 + (line/64%128)*64 + line%64

theorem sourceLeft17 (rows cols lanes : Nat) :
    leftCandidate17 rows cols lanes =
      [.assign .real [rows,lanes] "r17_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_5"⟩ (offsetLeft17 rows lanes)) .none .zero))] := rfl

theorem offsetLeft17_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft17 rows lanes) s = some (addressLeft17 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft17 rows lanes) s =
      some (fun i=>g%8*8192+i.1.val*64+i.2.1.val) :=
    matrix_line_eval M s rows lanes "r17_row" "r17_lane" "r17_group" 8 8192 64 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 8192 (eval_matrix_rem M s 8 (eval_matrix_quot M s 8192 basis))) (eval_matrix_scale M s 64 (eval_matrix_rem M s 128 (eval_matrix_quot M s 64 basis)))) (eval_matrix_rem M s 64 basis))

theorem offsetLeft17_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft17 rows lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft17 rows lanes) :=
    matrix_line_safe M b s rows lanes "r17_row" "r17_lane" "r17_group" 8 8192 64
  simp only [offsetLeft17,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft17_bounded {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) :
    addressLeft17 g i < 65536 := by
  let line := g%8*8192+i.1.val*64+i.2.1.val
  change (line/8192%8)*8192 + (line/64%128)*64 + line%64 < 65536
  have h0 := Nat.mod_lt (line/8192) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt (line/64) (show 0 < 128 by decide)
  have h2 := Nat.mod_lt line (show 0 < 64 by decide)
  omega

def loadLeft17 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r17_left" .real [rows,lanes] (fun i => (s.mem "candidate_vto_copy_5" (addressLeft17 g i)).read .real)

theorem traceLeft17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (b : RegionName→Nat) (capacity : 65536 ≤ b "candidate_vto_copy_5") :
    Trace (model rest) b (leftCandidate17 rows cols lanes) s (loadLeft17 rows cols lanes s g) := by
  rw [sourceLeft17]
  have address := offsetLeft17_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft17_safe _ b rows cols lanes s)
      (fun i=> (addressLeft17_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft17
#axiomsClean offsetLeft17_eval
#axiomsClean offsetLeft17_safe
#axiomsClean addressLeft17_bounded
#axiomsClean traceLeft17
end
end VeriTile.Triton.FP.FA4MLA.Prefill

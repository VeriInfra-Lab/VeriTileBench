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

def lineLeft20 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  matrixLine rows lanes "r20_row" "r20_lane" "r20_group" 8 65536 512

def offsetLeft20 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  let line := lineLeft20 rows lanes
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 65536) 8) 65536) (matrixScale (matrixRem (matrixQuot line 512) 128) 512)) (matrixRem (line) 512)

def addressLeft20 {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) : Nat :=
  let line := g%8*65536+i.1.val*512+i.2.1.val
  (line/65536%8)*65536 + (line/512%128)*512 + line%512

theorem sourceLeft20 (rows cols lanes : Nat) :
    leftCandidate20 rows cols lanes =
      [.assign .real [rows,lanes] "r20_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_7"⟩ (offsetLeft20 rows lanes)) .none .zero))] := rfl

theorem offsetLeft20_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate20 rows cols lanes s) (group : GroupCandidate20 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft20 rows lanes) s = some (addressLeft20 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft20 rows lanes) s =
      some (fun i=>g%8*65536+i.1.val*512+i.2.1.val) :=
    matrix_line_eval M s rows lanes "r20_row" "r20_lane" "r20_group" 8 65536 512 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 65536 (eval_matrix_rem M s 8 (eval_matrix_quot M s 65536 basis))) (eval_matrix_scale M s 512 (eval_matrix_rem M s 128 (eval_matrix_quot M s 512 basis)))) (eval_matrix_rem M s 512 basis))

theorem offsetLeft20_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft20 rows lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft20 rows lanes) :=
    matrix_line_safe M b s rows lanes "r20_row" "r20_lane" "r20_group" 8 65536 512
  simp only [offsetLeft20,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft20_bounded {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) :
    addressLeft20 g i < 524288 := by
  let line := g%8*65536+i.1.val*512+i.2.1.val
  change (line/65536%8)*65536 + (line/512%128)*512 + line%512 < 524288
  have h0 := Nat.mod_lt (line/65536) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt (line/512) (show 0 < 128 by decide)
  have h2 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadLeft20 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r20_left" .real [rows,lanes] (fun i => (s.mem "candidate_vto_copy_7" (addressLeft20 g i)).read .real)

theorem traceLeft20 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate20 rows cols lanes s) (group : GroupCandidate20 g s)
    (b : RegionName→Nat) (capacity : 524288 ≤ b "candidate_vto_copy_7") :
    Trace (model rest) b (leftCandidate20 rows cols lanes) s (loadLeft20 rows cols lanes s g) := by
  rw [sourceLeft20]
  have address := offsetLeft20_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft20_safe _ b rows cols lanes s)
      (fun i=> (addressLeft20_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft20
#axiomsClean offsetLeft20_eval
#axiomsClean offsetLeft20_safe
#axiomsClean addressLeft20_bounded
#axiomsClean traceLeft20
end
end VeriTile.Triton.FP.FA4MLA.Prefill

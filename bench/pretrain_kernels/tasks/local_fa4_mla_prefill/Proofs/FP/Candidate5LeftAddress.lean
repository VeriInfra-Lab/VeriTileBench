import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate5Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft5 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  matrixLine rows lanes "r5_row" "r5_lane" "r5_group" 8 65536 512

def offsetLeft5 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  let line := lineLeft5 rows lanes
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 65536) 8) 65536) (matrixScale (matrixRem (matrixQuot line 512) 128) 512)) (matrixRem (line) 512)

def addressLeft5 {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) : Nat :=
  let line := g%8*65536+i.1.val*512+i.2.1.val
  (line/65536%8)*65536 + (line/512%128)*512 + line%512

theorem sourceLeft5 (rows cols lanes : Nat) :
    leftCandidate5 rows cols lanes =
      [.assign .real [rows,lanes] "r5_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy_2"⟩ (offsetLeft5 rows lanes)) .none .zero))] := rfl

theorem offsetLeft5_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate5 rows cols lanes s) (group : GroupCandidate5 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft5 rows lanes) s = some (addressLeft5 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft5 rows lanes) s =
      some (fun i=>g%8*65536+i.1.val*512+i.2.1.val) :=
    matrix_line_eval M s rows lanes "r5_row" "r5_lane" "r5_group" 8 65536 512 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 65536 (eval_matrix_rem M s 8 (eval_matrix_quot M s 65536 basis))) (eval_matrix_scale M s 512 (eval_matrix_rem M s 128 (eval_matrix_quot M s 512 basis)))) (eval_matrix_rem M s 512 basis))

theorem offsetLeft5_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft5 rows lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft5 rows lanes) :=
    matrix_line_safe M b s rows lanes "r5_row" "r5_lane" "r5_group" 8 65536 512
  simp only [offsetLeft5,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft5_bounded {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) :
    addressLeft5 g i < 524288 := by
  let line := g%8*65536+i.1.val*512+i.2.1.val
  change (line/65536%8)*65536 + (line/512%128)*512 + line%512 < 524288
  have h0 := Nat.mod_lt (line/65536) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt (line/512) (show 0 < 128 by decide)
  have h2 := Nat.mod_lt line (show 0 < 512 by decide)
  omega

def loadLeft5 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r5_left" .real [rows,lanes] (fun i => (s.mem "candidate_vto_copy_2" (addressLeft5 g i)).read .real)

theorem traceLeft5 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate5 rows cols lanes s) (group : GroupCandidate5 g s)
    (b : RegionName→Nat) (capacity : 524288 ≤ b "candidate_vto_copy_2") :
    Trace (model rest) b (leftCandidate5 rows cols lanes) s (loadLeft5 rows cols lanes s g) := by
  rw [sourceLeft5]
  have address := offsetLeft5_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft5_safe _ b rows cols lanes s)
      (fun i=> (addressLeft5_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft5
#axiomsClean offsetLeft5_eval
#axiomsClean offsetLeft5_safe
#axiomsClean addressLeft5_bounded
#axiomsClean traceLeft5
end
end VeriTile.Triton.FP.FA4MLA.Prefill

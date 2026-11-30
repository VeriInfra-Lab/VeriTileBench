import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate2Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineLeft2 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  matrixLine rows lanes "r2_row" "r2_lane" "r2_group" 8 8192 64

def offsetLeft2 (rows lanes : Nat) : Op .nat [rows,lanes] :=
  let line := lineLeft2 rows lanes
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 8192) 8) 8192) (matrixScale (matrixRem (matrixQuot line 64) 128) 64)) (matrixRem (line) 64)

def addressLeft2 {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) : Nat :=
  let line := g%8*8192+i.1.val*64+i.2.1.val
  (line/8192%8)*8192 + (line/64%128)*64 + line%64

theorem sourceLeft2 (rows cols lanes : Nat) :
    leftCandidate2 rows cols lanes =
      [.assign .real [rows,lanes] "r2_left" (.compute (.load .fp32 (.region ⟨"candidate_vto_copy"⟩ (offsetLeft2 rows lanes)) .none .zero))] := rfl

theorem offsetLeft2_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s) :
    FP.Structural.evalOp M (some .fp32) (offsetLeft2 rows lanes) s = some (addressLeft2 g) := by
  have basis : FP.Structural.evalOp M (some .fp32) (lineLeft2 rows lanes) s =
      some (fun i=>g%8*8192+i.1.val*64+i.2.1.val) :=
    matrix_line_eval M s rows lanes "r2_row" "r2_lane" "r2_group" 8 8192 64 g axes.row axes.reduction group
  exact (eval_matrix_add M s (eval_matrix_add M s (eval_matrix_scale M s 8192 (eval_matrix_rem M s 8 (eval_matrix_quot M s 8192 basis))) (eval_matrix_scale M s 64 (eval_matrix_rem M s 128 (eval_matrix_quot M s 64 basis)))) (eval_matrix_rem M s 64 basis))

theorem offsetLeft2_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M (some .fp32) b s (offsetLeft2 rows lanes) := by
  have base : Safety.safeOp M (some .fp32) b s (lineLeft2 rows lanes) :=
    matrix_line_safe M b s rows lanes "r2_row" "r2_lane" "r2_group" 8 8192 64
  simp only [offsetLeft2,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressLeft2_bounded {rows lanes : Nat} (g : Nat) (i : TileIndex [rows,lanes]) :
    addressLeft2 g i < 65536 := by
  let line := g%8*8192+i.1.val*64+i.2.1.val
  change (line/8192%8)*8192 + (line/64%128)*64 + line%64 < 65536
  have h0 := Nat.mod_lt (line/8192) (show 0 < 8 by decide)
  have h1 := Nat.mod_lt (line/64) (show 0 < 128 by decide)
  have h2 := Nat.mod_lt line (show 0 < 64 by decide)
  omega

def loadLeft2 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r2_left" .real [rows,lanes] (fun i => (s.mem "candidate_vto_copy" (addressLeft2 g i)).read .real)

theorem traceLeft2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s)
    (b : RegionName→Nat) (capacity : 65536 ≤ b "candidate_vto_copy") :
    Trace (model rest) b (leftCandidate2 rows cols lanes) s (loadLeft2 rows cols lanes s g) := by
  rw [sourceLeft2]
  have address := offsetLeft2_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_fp32_load _ _ _ _ _ _ _ address,
    safe_fp32_load _ _ _ _ _ _ _ _ address (offsetLeft2_safe _ b rows cols lanes s)
      (fun i=> (addressLeft2_bounded g i).trans_le capacity)⟩

#axiomsClean sourceLeft2
#axiomsClean offsetLeft2_eval
#axiomsClean offsetLeft2_safe
#axiomsClean addressLeft2_bounded
#axiomsClean traceLeft2
end
end VeriTile.Triton.FP.FA4MLA.Prefill

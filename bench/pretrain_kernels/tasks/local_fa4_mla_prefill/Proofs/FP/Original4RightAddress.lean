import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original4Setup
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def lineRight4 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  matrixLine lanes cols "r4_lane" "r4_col" "r4_group" 16 73728 128

def offsetRight4 (lanes cols : Nat) : Op .nat [lanes,cols] :=
  let line := lineRight4 lanes cols
  matrixAdd (matrixAdd (matrixScale (matrixRem (matrixQuot line 589824) 2) 73728) (matrixScale (matrixRem (line) 128) 576)) (matrixRem (matrixQuot line 128) 576)

def addressRight4 {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) : Nat :=
  let line := g%16*73728+i.1.val*128+i.2.1.val
  (line/589824%2)*73728 + (line%128)*576 + line/128%576

theorem sourceRight4 (rows cols lanes : Nat) :
    rightOriginal4 rows cols lanes =
      [.assign .bf16 [lanes,cols] "r4_right" (.alg (.load .bf16 (.region ⟨"vcat_1"⟩ (offsetRight4 lanes cols)) .none .zero))] := rfl

theorem offsetRight4_eval (M : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s) :
    FP.Structural.evalOp M none (offsetRight4 lanes cols) s = some (addressRight4 g) := by
  have basis : FP.Structural.evalOp M none (lineRight4 lanes cols) s =
      some (fun i=>g%16*73728+i.1.val*128+i.2.1.val) :=
    matrix_line_eval M s lanes cols "r4_lane" "r4_col" "r4_group" 16 73728 128 g axes.reduction axes.col group
  exact (eval_matrix_add M s
      (eval_matrix_add M s
      (eval_matrix_scale M s 73728 (eval_matrix_rem M s 2 (eval_matrix_quot M s 589824 basis)))
      (eval_matrix_scale M s 576 (eval_matrix_rem M s 128 basis)))
      (eval_matrix_rem M s 576 (eval_matrix_quot M s 128 basis)))

theorem offsetRight4_safe (M : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word) :
    Safety.safeOp M none b s (offsetRight4 lanes cols) := by
  have base : Safety.safeOp M none b s (lineRight4 lanes cols) :=
    matrix_line_safe M b s lanes cols "r4_lane" "r4_col" "r4_group" 16 73728 128
  simp only [offsetRight4,matrixAdd,matrixScale,matrixQuot,matrixRem,
    Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_31,Safety.safeOp.eq_34,Safety.safeOp.eq_3,base,and_self]

theorem addressRight4_bounded {lanes cols : Nat} (g : Nat) (i : TileIndex [lanes,cols]) :
    addressRight4 g i < 147456 := by
  let line := g%16*73728+i.1.val*128+i.2.1.val
  change (line/589824%2)*73728 + (line%128)*576 + line/128%576 < 147456
  have h0 := Nat.mod_lt (line/589824) (show 0 < 2 by decide)
  have h1 := Nat.mod_lt line (show 0 < 128 by decide)
  have h2 := Nat.mod_lt (line/128) (show 0 < 576 by decide)
  omega

def loadRight4 (rows cols lanes : Nat) (s : State Word) (g : Nat) : State Word :=
  s.setReg "r4_right" .bf16 [lanes,cols] (fun i => (s.mem "vcat_1" (addressRight4 g i)).read .bf16)

theorem traceRight4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (b : RegionName→Nat) (capacity : 147456 ≤ b "vcat_1") :
    Trace (model rest) b (rightOriginal4 rows cols lanes) s (loadRight4 rows cols lanes s g) := by
  rw [sourceRight4]
  have address := offsetRight4_eval (model rest) rows cols lanes s g axes group
  exact ⟨run_bf16_load _ _ _ _ _ _ _ address,
    safe_bf16_load _ _ _ _ _ _ _ _ address (offsetRight4_safe _ b rows cols lanes s)
      (fun i=> (addressRight4_bounded g i).trans_le capacity)⟩

#axiomsClean sourceRight4
#axiomsClean offsetRight4_eval
#axiomsClean offsetRight4_safe
#axiomsClean addressRight4_bounded
#axiomsClean traceRight4
end
end VeriTile.Triton.FP.FA4MLA.Prefill

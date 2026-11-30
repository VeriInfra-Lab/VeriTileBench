import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.MetadataRoutes
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.WitnessIO

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.AdmittedInput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PaddedRoutes
open VeriTile.Triton.FP.PermutePair (Word negativeInput sample)
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def vals : (IO.FP.io Word).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => negativeInput
  · exact fun j => parameterWord 5 214 j.1.val

def state : State Word :=
  { sample with mem := fun buf i =>
      if buf = "parameter0" then Cell.mk .real (parameterWord 5 214 i) else sample.mem buf i }

theorem inputs : (IO.FP.io Word).InputCells vals state := by
  intro port j _
  fin_cases port
  · rfl
  · change Cell.mk .real (parameterWord 5 214 (TileShape.linearIndex [32768] j)) = Cell.mk .real (parameterWord 5 214 j.1.val)
    simp [TileShape.linearIndex, TileShape.product]

theorem in_bounds : (IO.FP.io Word).InBounds FPWitness.bounds vals := FPWitness.in_bounds

theorem score_at (row : Fin 256) (expert : Fin 128) :
    IO.parameter0Equiv (fun j : Fin 32768 => decode (vals (1 : Fin 2) (j, PUnit.unit))) row expert =
    rowScore 5 214 row.val expert.val := by
  change decode (parameterWord 5 214 _) = _
  convert read_parameter 5 214 row.val expert using 2 <;> simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem ranked (row : Fin 256) (lane : Fin 6) :
    rankAt 5 (extra 5 214 row.val) lane.val = if lane.val < 5 then lane.val else extra 5 214 row.val := by
  have small : extra 5 214 row.val - 5 < 43 := by unfold extra; split <;> omega
  have eqn : 5 + (extra 5 214 row.val - 5) = extra 5 214 row.val := by unfold extra; split <;> omega
  simpa only [eqn] using sixth_route ⟨_,small⟩ lane

private theorem scatter_at (row : Fin 256) (expert : Fin 128) :
    ((List.finRange 6).foldl (fun keep (lane : Fin 6) =>
      if (rankAt 5 (extra 5 214 row.val) lane.val : Int) = (expert.val : Int) then Bool.true else keep)
      Bool.false) = decide (picked 5 214 row.val expert.val) := by
  simp only [ranked]
  change _ = decide (expert.val < 5 ∨ expert.val = extra 5 214 row.val)
  generalize extra 5 214 row.val = chosen
  change (if ((chosen : Int) = (expert.val : Int)) then Bool.true else
    (if (4 : Int) = (expert.val : Int) then Bool.true else
    (if (3 : Int) = (expert.val : Int) then Bool.true else
    (if (2 : Int) = (expert.val : Int) then Bool.true else
    (if (1 : Int) = (expert.val : Int) then Bool.true else
    (if (0 : Int) = (expert.val : Int) then Bool.true else Bool.false)))))) = _
  by_cases small : expert.val < 5
  · have : expert.val = 0 ∨ expert.val = 1 ∨ expert.val = 2 ∨ expert.val = 3 ∨ expert.val = 4 := by omega
    rcases this with h|h|h|h|h <;> simp [h] 
  · have h0 : (0:Int) ≠ expert.val := by omega
    have h1 : (1:Int) ≠ expert.val := by omega
    have h2 : (2:Int) ≠ expert.val := by omega
    have h3 : (3:Int) ≠ expert.val := by omega
    have h4 : (4:Int) ≠ expert.val := by omega
    simp [small,h0,h1,h2,h3,h4,eq_comm]

theorem metadata : IO.FP.metadataAdmissible decode vals := by
  unfold IO.FP.metadataAdmissible
  simp only [Nat.mod_eq_of_lt (Fin.isLt _), score_at, ordered_scores]
  simp only [← rankAt.eq_1]
  let flag (row : Fin 256) (expert : Fin 128) :=
    ((List.finRange 6).foldl (fun keep (lane : Fin 6) =>
      if (rankAt 5 (extra 5 214 row.val) lane.val : Int) = (expert.val : Int) then Bool.true else keep) Bool.false)
  let total (f : Fin 256 → Fin 128 → Bool) : Int :=
    ∑ e : Fin 128, (((∑ row : Fin 256, if f row e then (1:Int) else 0) + 15) / 16) * 16
  let recast (x : Bool) : Bool := decide ((if x then (1:Int) else 0) ≠ 0)
  have idem (x : Bool) : recast x = x := by cases x <;> decide
  change total (fun row e => recast (flag row e)) = 2176
  simp only [idem]
  have masks : flag = fun row e => decide (picked 5 214 row.val e.val) := funext fun row => funext fun e => scatter_at row e
  rw [masks]
  simpa only [total,decide_eq_true_eq,paddedCount,count] using capacity_six

#axiomsClean inputs
#axiomsClean in_bounds
#axiomsClean metadata
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.AdmittedInput

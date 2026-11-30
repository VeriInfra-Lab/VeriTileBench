import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.MetadataRoutes
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.WitnessIO

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_padded.AdmittedInput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PaddedRoutes
open VeriTile.Triton.FP.PermutePair (Word negativeInput sample)
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def vals : (IO.FP.io Word).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun j => parameterWord 0 150 j.1.val
  · exact fun _ => negativeInput

def state : State Word :=
  { sample with mem := fun buf i =>
      if buf = "parameter0" then Cell.mk .real (parameterWord 0 150 i) else sample.mem buf i }

theorem inputs : (IO.FP.io Word).InputCells vals state := by
  intro port j _
  fin_cases port
  · change Cell.mk .real (parameterWord 0 150 (TileShape.linearIndex [32768] j)) = Cell.mk .real (parameterWord 0 150 j.1.val)
    simp [TileShape.linearIndex, TileShape.product]
  · rfl

theorem in_bounds : (IO.FP.io Word).InBounds FPWitness.bounds vals := FPWitness.in_bounds

theorem score_at (row : Fin 256) (expert : Fin 128) :
    IO.parameter0Equiv (fun j : Fin 32768 => decode (vals (0 : Fin 2) (j, PUnit.unit))) row expert =
    rowScore 0 150 row.val expert.val := by
  change decode (parameterWord 0 150 _) = _
  convert read_parameter 0 150 row.val expert using 2 <;> simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem ranked (row : Fin 256) (lane : Fin 1) :
    rankAt 0 (extra 0 150 row.val) lane.val = extra 0 150 row.val := by
  obtain rfl := Fin.eq_zero lane
  have h : extra 0 150 row.val < 107 := by unfold extra; split <;> omega
  exact first_route ⟨_,h⟩

private theorem scatter_at (row : Fin 256) (expert : Fin 128) :
    ((List.finRange 1).foldl (fun keep (lane : Fin 1) =>
      if (rankAt 0 (extra 0 150 row.val) lane.val : Int) = (expert.val : Int) then Bool.true else keep)
      Bool.false) = decide (picked 0 150 row.val expert.val) := by
  simp only [ranked]
  change _ = decide (expert.val < 0 ∨ expert.val = extra 0 150 row.val)
  generalize extra 0 150 row.val = chosen
  change (if (chosen : Int) = (expert.val : Int) then Bool.true else Bool.false) = _
  simp [eq_comm]

theorem metadata : IO.FP.metadataAdmissible decode vals := by
  unfold IO.FP.metadataAdmissible
  simp only [Nat.mod_eq_of_lt (Fin.isLt _), score_at, ordered_scores]
  simp only [← rankAt.eq_1]
  let flag (row : Fin 256) (expert : Fin 128) :=
    ((List.finRange 1).foldl (fun keep (lane : Fin 1) =>
      if (rankAt 0 (extra 0 150 row.val) lane.val : Int) = (expert.val : Int) then Bool.true else keep) Bool.false)
  let total (f : Fin 256 → Fin 128 → Bool) : Int :=
    ∑ e : Fin 128, (((∑ row : Fin 256, if f row e then (1:Int) else 0) + 15) / 16) * 16
  let recast (x : Bool) : Bool := decide ((if x then (1:Int) else 0) ≠ 0)
  have idem (x : Bool) : recast x = x := by cases x <;> decide
  change total flag = 1856 ∧ total (fun row e => recast (flag row e)) = 1856
  simp only [idem]
  have masks : flag = fun row e => decide (picked 0 150 row.val e.val) := funext fun row => funext fun e => scatter_at row e
  rw [masks]
  simpa only [total,decide_eq_true_eq,paddedCount,count] using And.intro capacity_one capacity_one

#axiomsClean inputs
#axiomsClean in_bounds
#axiomsClean metadata
end
end VeriTile.Bench.PretrainKernels.local_fused_permute_padded.AdmittedInput

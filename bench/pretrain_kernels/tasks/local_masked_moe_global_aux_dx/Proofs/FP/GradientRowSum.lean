import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RowSum
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal62
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate58

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open CounterexampleWords (F32 sum16)
open CounterexampleInputs (model)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

theorem sum_readback (rest : Algebra Word) (source : List ComputeStmt) (s t : State Word)
    (stem : String) (input output : RegionName)
    (same : source = NumericStages.rowSumSource stem 32 input output)
    (ran : run (model rest) source s = some t) (row : Fin 32) (words : Nat → F32)
    (readCells : ∀ lane : Fin 16, s.mem input (row.val * 16 + lane.val) =
      Cell.mk .real (store32 (words lane.val))) :
    t.mem output row.val = Cell.mk .real (store32 (sum16 words)) := by
  rw [same] at ran
  let eval := NumericStages.rowSumRun stem rest 32 input output s
  have states := Option.some.inj (ran.symm.trans eval.property)
  have values := NumericStages.rowSum_at stem rest 32 input output s row (fun lane => words lane.val) readCells
  have wordTotal :
      (List.finRange 16).foldl (fun acc (lane : Fin 16) => FP.add .ieeeValue acc (words lane.val))
        (FP.Value.zero .fp32) = sum16 words := by
    unfold sum16
    rw [← List.map_coe_finRange_eq_range, List.foldl_map]
  exact (congrArg (fun (state : State Word) => state.mem output row.val) states).trans
    (by simpa only [wordTotal] using values)

theorem original62_at (rest : Algebra Word) (s : State Word) (row : Fin 32) (words : Nat → F32)
    (readCells : ∀ lane : Fin 16, s.mem "vmul_19" (row.val * 16 + lane.val) =
      Cell.mk .real (store32 (words lane.val))) :
    (Backward.Original62.evaluate rest 32 s).val.mem "vsum_13" row.val =
      Cell.mk .real (store32 (sum16 words)) :=
  sum_readback rest (Backward.Original62.source 32).surfaceBody s _ "r62" "vmul_19" "vsum_13"
    rfl (Backward.Original62.evaluate rest 32 s).property row words readCells

theorem candidate58_at (rest : Algebra Word) (s : State Word) (row : Fin 32) (words : Nat → F32)
    (readCells : ∀ lane : Fin 16, s.mem "candidate_vmul_17" (row.val * 16 + lane.val) =
      Cell.mk .real (store32 (words lane.val))) :
    (Backward.Candidate58.evaluate rest 32 s).val.mem "candidate_vsum_13" row.val =
      Cell.mk .real (store32 (sum16 words)) :=
  sum_readback rest (Backward.Candidate58.source 32).surfaceBody s _ "r58" "candidate_vmul_17"
    "candidate_vsum_13" rfl (Backward.Candidate58.evaluate rest 32 s).property row words readCells

#axiomsClean original62_at
#axiomsClean candidate58_at

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private abbrev source :=
  (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SourceLayout.candidate.drop 266).take 8
private abbrev former := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev bounds := WitnessInput.bounds
private abbrev target := (Kernels.candidate.surfaceBody.drop 398).take 8

private def names : Renaming :=
  ⟨(Equiv.swap "r51_row" "r77_row").trans (Equiv.swap "r51_col" "r77_col")
     |>.trans (Equiv.swap "r51_lane" "r77_lane") |>.trans (Equiv.swap "r51_left" "r77_left")
     |>.trans (Equiv.swap "r51_right" "r77_right") |>.trans (Equiv.swap "r51_value" "r77_value"),
   Equiv.swap "candidate_vmm_8" "candidate_vmm_4"⟩

private theorem binding : ProgramCorrespondence names source target := by
  prove_register_correspondence

private def ports : List RegionName := ["input1", "candidate_vto_copy_6", "candidate_vmm_8"]

private theorem capacity (r : RegionName) (inside : r ∈ ports) : former r = sourceBounds names bounds r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names bounds p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem transfer (M : Algebra Word) : Transfers M former (sourceBounds names bounds) source := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) bounds target s t ∧
      MemoryAs t "candidate_vmm_4" 262144 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateGradientProjection.execute
      (witnessRest (projectionRest (literalRest rest))) seed
      (source_memory (names := names) (by decide +kernel) gradient)
      (source_memory (names := names) (by decide +kernel) weights)
  have safe := trace (model rest) former (sourceBounds names bounds) source (transfer _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (model rest) bounds s t ran.ran safe,
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientProjection

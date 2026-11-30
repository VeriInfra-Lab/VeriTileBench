import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradientProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] Transfers

private abbrev limits := WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev source := (donor.surfaceBody.drop 398).take 8
private abbrev target := (Kernels.candidate.surfaceBody.drop 492).take 8

private def names : Renaming :=
  ⟨([("r77_row", "r91_row"), ("r77_col", "r91_col"), ("r77_lane", "r91_lane"),
     ("r77_left", "r91_left"), ("r77_right", "r91_right"), ("r77_value", "r91_value")] :
      List (RegName × RegName)).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    Equiv.swap "candidate_vmm_4" "candidate_vmm_8"⟩

private theorem binding : ProgramCorrespondence names source target := by
  prove_register_correspondence

private def ports : List RegionName := ["input1", "candidate_vto_copy_6", "candidate_vmm_4"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) source := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits target s t ∧
      MemoryAs t "candidate_vmm_8" 524288 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  have g : MemoryAs seed "input1" 131072 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "input1") (by decide +kernel) gradient
  have w : MemoryAs seed "candidate_vto_copy_6" 1048576 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel) weight
  obtain ⟨t, ran, observed⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjection.execute M seed g w
  have safe := trace (model M) former (sourceBounds names limits) source (bounded _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (model M) limits s t ran.ran safe,
    target_memory (names := names) (target := "candidate_vmm_8") (by decide +kernel) observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradientProjection

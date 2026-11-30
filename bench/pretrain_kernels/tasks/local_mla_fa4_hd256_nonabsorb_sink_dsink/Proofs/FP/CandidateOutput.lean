import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000
attribute [local irreducible] Transfers

private abbrev former := local_mla_fa4_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := local_mla_fa4_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody.drop 476
private abbrev source := Kernels.candidate.surfaceBody.drop 476

private def ports : List RegionName :=
  ["candidate_vto_copy_32", "candidate_vto_copy_34", "candidate_vadd_8", "out"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem binding : donor = source := rfl

private theorem transfer (M : Algebra Word) : Transfers M former limits donor := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_32" 8 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vto_copy_34" 8 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits source s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, ran, result⟩ := local_mla_fa4_nonabsorb_sink_dsink.CandidateOutput.execute rest s left right
  have checked : Trace (model rest) limits donor s t := ⟨ran.ran, trace _ _ _ _ (transfer _) _ ran.safe⟩
  exact ⟨t, binding ▸ checked, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateOutput

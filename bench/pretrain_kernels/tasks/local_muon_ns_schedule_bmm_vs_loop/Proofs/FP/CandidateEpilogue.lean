import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateEpilogue

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateEpilogue

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue (decaySourceAt updateSourceAt decayRunAt updateRunAt
  decay_safe_at update_safe_at decay_frame_at update_frame_at decay_typed_at update_typed_at)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section

abbrev decaySource (width : Nat) := decaySourceAt width "r35"
abbrev updateSource (width : Nat) := updateSourceAt width "r36" "candidate_vbaddbmm_19"

theorem decay_exact : (decaySource 131072).surfaceBody = StageSources.candidateStages[35]! := rfl
theorem update_exact : (updateSource 131072).surfaceBody = StageSources.candidateStages[36]! := rfl

abbrev decayRun (M : Algebra Carrier) (width : Nat) := decayRunAt M width "r35"
abbrev updateRun (M : Algebra Carrier) (width : Nat) := updateRunAt M width "r36" "candidate_vbaddbmm_19"
abbrev decay_safe (M : Algebra Carrier) (width : Nat) := decay_safe_at M width "r35"
abbrev update_safe (M : Algebra Carrier) (width : Nat) := update_safe_at M width "r36" "candidate_vbaddbmm_19"
abbrev decay_frame (M : Algebra Carrier) (width : Nat) := decay_frame_at M width "r35"
abbrev update_frame (M : Algebra Carrier) (width : Nat) := update_frame_at M width "r36" "candidate_vbaddbmm_19"
abbrev decay_typed (M : Algebra Carrier) (width : Nat) := decay_typed_at M width "r35"
abbrev update_typed (M : Algebra Carrier) (width : Nat) := update_typed_at M width "r36" "candidate_vbaddbmm_19"

#axiomsClean decay_exact
#axiomsClean update_exact

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateEpilogue

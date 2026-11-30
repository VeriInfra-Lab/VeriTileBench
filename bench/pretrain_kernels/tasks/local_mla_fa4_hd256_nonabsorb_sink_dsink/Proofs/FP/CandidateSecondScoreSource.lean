import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSecondHeadWidening64
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSecondHeadWidening65
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkMatrixCandidate66
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate67
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate68
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate69
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate70
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate71
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSecondScoreSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf headLane headLane32 scoreWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkSecondHeadWidening
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
  (widthCandidate66 widthCandidate67 widthCandidate68 widthCandidate69 widthCandidate70 widthCandidate71
  widthCandidate67_exact widthCandidate68_exact widthCandidate69_exact widthCandidate70_exact widthCandidate71_exact)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000
attribute [local irreducible] Transfers

private abbrev target := Kernels.candidate.surfaceBody
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev bounds := WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds

def dotNames : Renaming :=
  ⟨(Equiv.swap "r68_z" "r66_z").trans (Equiv.swap "r69_z" "r67_z")
      |>.trans (List.formPerm (["r70_value", "r68_value", "r66_value"] : List RegName))
      |>.trans (Equiv.swap "r69_value" "r67_value")
      |>.trans (Equiv.swap "r70_row" "r68_row")
      |>.trans (Equiv.swap "r70_col" "r68_col")
      |>.trans (Equiv.swap "r70_lane" "r68_lane")
      |>.trans (Equiv.swap "r70_group" "r68_group")
      |>.trans (Equiv.swap "r70_left" "r68_left")
      |>.trans (Equiv.swap "r70_right" "r68_right"),
    List.formPerm (["candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28"] : List RegionName)⟩

def maskNames : Renaming :=
  Renaming.registerOnly
    ((List.formPerm (["r75_z", "r73_z", "r71_z", "r69_z"] : List RegName))
      |>.trans (List.formPerm (["r74_z", "r72_z", "r70_z"] : List RegName))
      |>.trans (List.formPerm (["r75_value", "r73_value", "r71_value", "r69_value"] : List RegName))
      |>.trans (List.formPerm (["r74_value", "r72_value", "r70_value"] : List RegName)))

theorem dots_source :
    ProgramCorrespondence dotNames ((widthCandidate64 262144).surfaceBody ++ (widthCandidate65 262144).surfaceBody ++
      (widthCandidate66 32768 16384 128 128).surfaceBody) ((target.drop 341).take 14) := by
  prove_register_correspondence

private abbrev maskCode :=
  (widthCandidate67 131072).surfaceBody ++ (widthCandidate68 128).surfaceBody ++
  (widthCandidate69 128).surfaceBody ++ (widthCandidate70 16384).surfaceBody ++
  (widthCandidate71 131072).surfaceBody

private theorem mask_layout : maskCode = (donor.drop 364).take 22 := by
  unfold maskCode
  rw [widthCandidate67_exact, widthCandidate68_exact, widthCandidate69_exact, widthCandidate70_exact, widthCandidate71_exact]
  rfl

private theorem mask_binding :
    ProgramCorrespondence maskNames maskCode ((target.drop 355).take 22) := by
  prove_register_correspondence

theorem mask_source :
    ProgramCorrespondence maskNames ((donor.drop 364).take 22) ((target.drop 355).take 22) :=
  mask_layout ▸ mask_binding

private def maskPorts : List RegionName :=
  ["candidate_vbmm_4", "candidate_vmul_21", "candidate_vadd_7", "candidate_vsub_3",
    "candidate_vgt_1", "candidate_vmasked_fill_3"]

private theorem mask_capacity (r : RegionName) (used : r ∈ maskPorts) :
    former r = sourceBounds maskNames bounds r := by
  have checked : maskPorts.all (fun p => decide (former p = sourceBounds maskNames bounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem mask_transfer (M : Algebra Word) :
    Transfers M former (sourceBounds maskNames bounds) ((donor.drop 364).take 22) := by
  rw [← mask_layout]
  prove_bound_transfer mask_capacity

#axiomsClean dots_source
#axiomsClean mask_source
#axiomsClean mask_transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSecondScoreSource

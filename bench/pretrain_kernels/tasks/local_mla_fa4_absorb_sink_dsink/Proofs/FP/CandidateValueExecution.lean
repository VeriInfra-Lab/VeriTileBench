import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateFirstValueSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateSecondValueSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model candidate63 candidate74)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16500000

private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev donorLimits := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds

private def firstNames : Renaming :=
  ⟨(Equiv.swap "r63_row" "r67_row").trans ((Equiv.swap "r63_col" "r67_col").trans
    ((Equiv.swap "r63_lane" "r67_lane").trans ((Equiv.swap "r63_group" "r67_group").trans
    ((Equiv.swap "r63_left" "r67_left").trans ((Equiv.swap "r63_right" "r67_right").trans
    (Equiv.swap "r63_value" "r67_value")))))),
    Equiv.swap ("candidate_vto_copy_22" : RegionName) "candidate_vto_copy_25"⟩

private def secondNames : Renaming :=
  ⟨(Equiv.swap "r74_row" "r80_row").trans ((Equiv.swap "r74_col" "r80_col").trans
    ((Equiv.swap "r74_lane" "r80_lane").trans ((Equiv.swap "r74_group" "r80_group").trans
    ((Equiv.swap "r74_left" "r80_left").trans ((Equiv.swap "r74_right" "r80_right").trans
    (Equiv.swap "r74_value" "r80_value")))))),
    Equiv.swap ("candidate_vto_copy_25" : RegionName) "candidate_vto_copy_29"⟩

private theorem first_dot : ProgramCorrespondence firstNames candidate63.surfaceBody ((donor.drop 346).take 4) :=
  CandidateProjection.corresponding_stage67

private theorem second_dot : ProgramCorrespondence secondNames candidate74.surfaceBody ((donor.drop 412).take 4) :=
  CandidateProjection.corresponding_stage80

private theorem first_source :
    (widthCandidate62 131072).surfaceBody ++ (donor.drop 346).take 4 = (donor.drop 341).take 9 := rfl

private theorem second_source :
    (widthCandidate73 131072).surfaceBody ++ (donor.drop 412).take 4 = (donor.drop 407).take 9 := rfl

attribute [local irreducible] relabel runCandidate62 in
theorem first (M : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_2" 132096 CandidateNormalization.probabilityCell)
    (value : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 349).take 9) s t ∧
      MemoryAs t "candidate_vbmm_7" 131072 (fun _ => bf plus16) := by
  let names := CandidateFirstValueSource.names
  let input := relabel names.symm s
  let narrowed := runCandidate62 M 131072 input
  have narrowRun : Trace (model M) donorLimits (widthCandidate62 131072).surfaceBody input narrowed.val :=
    ⟨narrowed.property, safeCandidate62 M 131072 input donorLimits
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have weights := CandidateValueWeights.first M 131072 input (source_memory (names := names) (by decide +kernel) probs)
  have values : MemoryAs narrowed.val "candidate_vbmm_1" 262144 (fun _ => bf plus16) :=
    fun i live => (frameCandidate62 M 131072 input "candidate_vbmm_1" i (Or.inl (by decide))).trans
      (source_memory (names := names) (by decide +kernel) value i live)
  obtain ⟨u, proof, written⟩ := CandidateValueProducts.First.execute M (sourceBounds firstNames donorLimits)
    (relabel firstNames.symm narrowed.val)
    (source_memory (names := firstNames) (by decide +kernel) weights)
    (source_memory (names := firstNames) (by decide +kernel) values)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ran, safe⟩ := first_dot.transfer (model M) donorLimits narrowed.val u proof.ran proof.safe
  let t := relabel firstNames u
  have stage : Trace (model M) donorLimits ((donor.drop 346).take 4) narrowed.val t := ⟨ran, safe⟩
  have memory : MemoryAs t "candidate_vbmm_3" 131072 (fun _ => bf plus16) :=
    target_memory (names := firstNames) (by decide +kernel) written
  exact ⟨relabel names t, CandidateFirstValueSource.transport (model M) s t
    (pin (narrowRun.concat stage) first_source), target_memory (names := names) (by decide +kernel) memory⟩

attribute [local irreducible] relabel runCandidate73 in
theorem second (M : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_3" 132096 CandidateNormalization.probabilityCell)
    (value : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 426).take 9) s t ∧
      MemoryAs t "candidate_vbmm_9" 131072 (fun _ => bf plus16) := by
  let names := CandidateSecondValueSource.names
  let input := relabel names.symm s
  let narrowed := runCandidate73 M 131072 input
  have narrowRun : Trace (model M) donorLimits (widthCandidate73 131072).surfaceBody input narrowed.val :=
    ⟨narrowed.property, safeCandidate73 M 131072 input donorLimits
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have weights := CandidateValueWeights.second M 131072 input (source_memory (names := names) (by decide +kernel) probs)
  have values : MemoryAs narrowed.val "candidate_vbmm_1" 262144 (fun _ => bf plus16) :=
    fun i live => (frameCandidate73 M 131072 input "candidate_vbmm_1" i (Or.inl (by decide))).trans
      (source_memory (names := names) (by decide +kernel) value i live)
  obtain ⟨u, proof, written⟩ := CandidateValueProducts.Second.execute M (sourceBounds secondNames donorLimits)
    (relabel secondNames.symm narrowed.val)
    (source_memory (names := secondNames) (by decide +kernel) weights)
    (source_memory (names := secondNames) (by decide +kernel) values)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ran, safe⟩ := second_dot.transfer (model M) donorLimits narrowed.val u proof.ran proof.safe
  let t := relabel secondNames u
  have stage : Trace (model M) donorLimits ((donor.drop 412).take 4) narrowed.val t := ⟨ran, safe⟩
  have memory : MemoryAs t "candidate_vbmm_5" 131072 (fun _ => bf plus16) :=
    target_memory (names := secondNames) (by decide +kernel) written
  exact ⟨relabel names t, CandidateSecondValueSource.transport (model M) s t
    (pin (narrowRun.concat stage) second_source), target_memory (names := names) (by decide +kernel) memory⟩

#axiomsClean first_dot
#axiomsClean second_dot
#axiomsClean first
#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueExecution

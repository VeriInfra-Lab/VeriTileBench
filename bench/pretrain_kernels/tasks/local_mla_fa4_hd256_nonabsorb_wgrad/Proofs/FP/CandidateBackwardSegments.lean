import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateDotSource.Upstream
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateDotSource.Later
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateDotSource.Earlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateValueSource.LaterValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateValueSource.EarlierValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateValueSource.LaterKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateValueSource.EarlierKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateValueSource.LaterScatter
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateProbabilityAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateBackwardSegments

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward (arithmetic backend configured)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateValueDots (Half)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)
open CandidateProbabilityWords (narrowed value_word)
open CandidateFirstPass (keep)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

abbrev slice (start count : Nat) := (Kernels.candidate.surfaceBody.drop start).take count
private abbrev limits := WitnessInput.bounds

attribute [local irreducible] Kernels.candidate relabel in
theorem upstream (rest : Algebra Word) (s : State Word)
    (gradient : Zero16 s "input1" 131072) (weights : Zero16 s "candidate_vto_copy_6" 1048576) :
    ∃ t, Trace (backend rest) limits (slice 378 8) s t ∧ Zero16 t "candidate_vmm_4" 524288 := by
  let names := CandidateDotSource.names
  obtain ⟨t, ran, found⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjection.execute (arithmetic rest)
      (relabel names.symm s)
      (source_memory (names := names) (source := "input1") (by decide +kernel) gradient)
      (source_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel) weights)
  exact ⟨relabel names t, CandidateDotSource.Upstream.transport (backend rest) s t ran,
    target_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) found⟩

def valueStart : Half → Nat
  | .later => 386
  | .earlier => 438

def valueInput : Half → RegionName
  | .later => "candidate_vto_copy_26"
  | .earlier => "candidate_vto_copy_23"

def valueOutput : Half → RegionName
  | .later => "candidate_vbmm_6"
  | .earlier => "candidate_vbmm_9"

attribute [local irreducible] Kernels.candidate relabel in
theorem value (rest : Algebra Word) (half : Half) (s : State Word)
    (input : MemoryAs s (valueInput half) 131072 narrowed)
    (gradient : Zero16 s "candidate_vmm_4" 524288) :
    ∃ t, Trace (backend rest) limits (slice (valueStart half) 4) s t ∧
      Zero16 t (valueOutput half) 262144 := by
  let names := CandidateValueSource.names
  have weights : MemoryAs (relabel names.symm s) half.weights 131072 (fun i => bf (word i)) := by
    have same : names.regions half.weights = valueInput half := by cases half <;> decide +kernel
    exact source_memory (names := names) same (by simpa only [value_word] using input)
  obtain ⟨t, ran, found⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateValueDots.execute (arithmetic rest)
      half (relabel names.symm s) weights
      (source_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) gradient)
  have executed : Trace (backend rest) limits (slice (valueStart half) 4) s (relabel names t) := by
    cases half
    · exact CandidateValueSource.LaterValue.transport (backend rest) s t ran
    · exact CandidateValueSource.EarlierValue.transport (backend rest) s t ran
  have destination : names.regions half.output = valueOutput half := by cases half <;> decide +kernel
  exact ⟨relabel names t, executed, target_memory (names := names) destination found⟩

private def scoreHalf : Half → local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientDots.Half
  | .later => .later
  | .earlier => .earlier

def scoreStart : Half → Nat
  | .later => 390
  | .earlier => 442

attribute [local irreducible] Kernels.candidate relabel in
theorem score (rest : Algebra Word) (half : Half) (s : State Word)
    (gradient : Zero16 s "candidate_vmm_4" 524288) (values : Zero16 s "candidate_vbmm_1" 524288) :
    ∃ t, Trace (backend rest) limits (slice (scoreStart half) 4) s t ∧
      Zero16 t (CandidateProbabilityAdjoint.firstInput half) 131072 := by
  let names := CandidateDotSource.names
  obtain ⟨t, ran, found⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientDots.execute
    (arithmetic rest) (scoreHalf half) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) gradient)
    (source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) values)
  have executed : Trace (backend rest) limits (slice (scoreStart half) 4) s (relabel names t) := by
    cases half
    · exact CandidateDotSource.Later.transport (backend rest) s t ran
    · exact CandidateDotSource.Earlier.transport (backend rest) s t ran
  have destination : names.regions (scoreHalf half).output = CandidateProbabilityAdjoint.firstInput half := by
    cases half <;> decide +kernel
  exact ⟨relabel names t, executed, target_memory (names := names) destination found⟩

private def keyHalf : Half → local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateKeyDots.Half
  | .later => .later
  | .earlier => .earlier

def keyStart : Half → Nat
  | .later => 419
  | .earlier => 471

def queryRegion : Half → RegionName
  | .later => "candidate_vto_copy_24"
  | .earlier => "candidate_vto_copy_21"

def keyOutput : Half → RegionName
  | .later => "candidate_vbmm_8"
  | .earlier => "candidate_vbmm_11"

attribute [local irreducible] Kernels.candidate relabel in
theorem keys (rest : Algebra Word) (half : Half) (s : State Word)
    (query : MemoryAs s (queryRegion half) 262144
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))))
    (gradient : Zero32 s (CandidateProbabilityAdjoint.output half) 131072) :
    ∃ t, Trace (backend rest) limits (slice (keyStart half) 4) s t ∧ Zero32 t (keyOutput half) 262144 := by
  let names := CandidateValueSource.names
  have queryName : names.regions (keyHalf half).query = queryRegion half := by cases half <;> decide +kernel
  have gradientName : names.regions (keyHalf half).gradient = CandidateProbabilityAdjoint.output half := by
    cases half <;> decide +kernel
  obtain ⟨t, ran, found⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateKeyDots.execute
    (arithmetic rest) (keyHalf half) (relabel names.symm s)
    (source_memory (names := names) queryName query) (source_memory (names := names) gradientName gradient)
  have executed : Trace (backend rest) limits (slice (keyStart half) 4) s (relabel names t) := by
    cases half
    · exact CandidateValueSource.LaterKey.transport (backend rest) s t ran
    · exact CandidateValueSource.EarlierKey.transport (backend rest) s t ran
  have destination : names.regions (keyHalf half).output = keyOutput half := by cases half <;> decide +kernel
  exact ⟨relabel names t, executed, target_memory (names := names) destination found⟩

private abbrev sink := local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels.candidate.surfaceBody
private abbrev donorLimits := local_mla_fa4_hd256_nonabsorb_sink_wgrad.WitnessInput.bounds

private theorem placements :
    (sink.drop 458).take 5 ++ ((sink.drop 463).take 5 ++ (sink.drop 468).take 5) =
      (sink.drop 458).take 15 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem scatter (rest : Algebra Word) (s : State Word)
    (values : Zero16 s "candidate_vbmm_6" 262144) (keys : Zero32 s "candidate_vbmm_8" 262144) :
    ∃ t, Trace (backend rest) limits (slice 423 15) s t ∧
      Zero16 t "candidate_vslice_backward" 524288 ∧ Zero16 t "candidate_vslice_backward_1" 524288 := by
  let names := CandidateValueSource.names
  let seed := relabel names.symm s
  let base := configured rest
  obtain ⟨a, valuesRun, storedValues⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.ScatterValueLater.execute base seed
      (source_memory (names := names) (source := "candidate_vbmm_6") (by decide +kernel) values)
  obtain ⟨b, narrow, narrowedKeys⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.NarrowKeyLater.execute base a
      (keep valuesRun (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vbmm_8") (by decide +kernel) keys))
  obtain ⟨t, keysRun, storedKeys⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.ScatterKeyLater.execute base b narrowedKeys
  have ran : Trace (backend rest) donorLimits ((sink.drop 458).take 15) seed t :=
    pin (valuesRun.concat (narrow.concat keysRun)) placements
  exact ⟨relabel names t, CandidateValueSource.LaterScatter.transport (backend rest) s t ran,
    target_memory (names := names) (source := "candidate_vslice_backward_1") (by decide +kernel)
      (keep (narrow.concat keysRun) (by decide +kernel) storedValues),
    target_memory (names := names) (source := "candidate_vslice_backward_2") (by decide +kernel) storedKeys⟩

#axiomsClean upstream
#axiomsClean value
#axiomsClean score
#axiomsClean keys
#axiomsClean scatter
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateBackwardSegments

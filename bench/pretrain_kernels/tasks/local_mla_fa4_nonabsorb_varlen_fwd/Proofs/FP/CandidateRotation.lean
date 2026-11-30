import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotationSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.QueryHeadRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateRotation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (sine cosine sine_finite cosine_finite backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource (slice names)
open local_mla_fa4_absorb_varlen_fwd
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open QueryHeadWords (HeadZeros)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 12500000

abbrev Cosine := FP.cast .bf16 .ieeeValue (cosine zero32)
abbrev Sine := FP.cast .bf16 .ieeeValue (sine zero32)

private abbrev targetBody := Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_nonabsorb_varlen_fwd.BufferBounds.bounds
private abbrev sharedBody := local_mla_fa4_absorb_varlen_fwd.Kernels.candidate.surfaceBody
private abbrev sharedLimits := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds
private abbrev keyBody := local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev keyLimits := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds

private def queryPorts : List RegionName :=
  ["candidate_vmm_1", "candidate_vto_copy_14", "candidate_vto_copy_15", "candidate_vmul_13",
    "candidate_vmul_14", "candidate_vsub_4", "candidate_vmul_15", "candidate_vmul_16",
    "candidate_vadd_4", "candidate_vcat_4"]

private theorem query_capacity (r : RegionName) (used : r ∈ queryPorts) :
    sharedLimits r = limits r := by
  have checked : queryPorts.all (fun p => decide (sharedLimits p = limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

attribute [local irreducible] Transfers in
private theorem query_bounded (M : Algebra Word) : Transfers M sharedLimits limits (slice sharedBody 250 35) := by
  prove_bound_transfer query_capacity

private theorem query_source : slice sharedBody 250 35 = slice targetBody 250 35 := rfl

private def keyPorts : List RegionName :=
  ["vmm_2", "vto_copy_17", "vto_copy_18", "vmul_21", "vmul_22", "vsub_5",
    "vmul_23", "vmul_24", "vadd_6", "vcat_6"]

private theorem key_capacity (r : RegionName) (used : r ∈ keyPorts) :
    keyLimits r = sourceBounds names limits r := by
  have checked : keyPorts.all (fun p => decide (keyLimits p = sourceBounds names limits p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bindKey0 :
    ProgramCorrespondence names (slice keyBody 344 17) (slice targetBody 285 17) := by
  prove_gradient_correspondence

attribute [local irreducible] Transfers in
private theorem keyBounds0 (M : Algebra Word) :
    Transfers M keyLimits (sourceBounds names limits) (slice keyBody 344 17) := by
  prove_bound_transfer key_capacity

private theorem bindKey1 :
    ProgramCorrespondence names (slice keyBody 361 17) (slice targetBody 302 17) := by
  prove_gradient_correspondence

attribute [local irreducible] Transfers in
private theorem keyBounds1 (M : Algebra Word) :
    Transfers M keyLimits (sourceBounds names limits) (slice keyBody 361 17) := by
  prove_bound_transfer key_capacity

private theorem bindKey2 :
    ProgramCorrespondence names (slice keyBody 378 1) (slice targetBody 319 1) := by
  prove_gradient_correspondence

attribute [local irreducible] Transfers in
private theorem keyBounds2 (M : Algebra Word) :
    Transfers M keyLimits (sourceBounds names limits) (slice keyBody 378 1) := by
  prove_bound_transfer key_capacity

private theorem key_layout :
    slice keyBody 344 17 ++ (slice keyBody 361 17 ++ slice keyBody 378 1) = slice keyBody 344 35 := rfl

private theorem candidate_key_layout :
    slice targetBody 285 17 ++ (slice targetBody 302 17 ++ slice targetBody 319 1) = slice targetBody 285 35 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem key_transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M keyLimits (slice keyBody 344 35) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 285 35) s (relabel names t) := by
  have bind : ProgramCorrespondence names (slice keyBody 344 35) (slice targetBody 285 35) := by
    rw [← key_layout, ← candidate_key_layout]
    exact local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.join bindKey0
      (local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.join bindKey1 bindKey2)
  have caps : Transfers M keyLimits (sourceBounds names limits) (slice keyBody 344 35) := by
    rw [← key_layout]
    exact append (keyBounds0 M) (append (keyBounds1 M) (keyBounds2 M))
  exact bind.transfer_trace M limits s t ran.ran (trace M keyLimits (sourceBounds names limits) _ caps _ ran.safe)

private theorem layout :
    slice targetBody 250 35 ++ slice targetBody 285 35 = slice targetBody 250 70 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (cos : MemoryAs s "candidate_vto_copy_14" 32 (fun _ => bf Cosine))
    (sin : MemoryAs s "candidate_vto_copy_15" 32 (fun _ => bf Sine)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 250 70) s t ∧
      HeadZeros t "candidate_vcat_4" 8192 64 ∧ ZeroMemory t "candidate_vcat_5" 64 := by
  let M := backend rest
  have cf (_ : Nat) (_ : True) : ∃ sign magnitude, Cosine.decode = .finite sign magnitude :=
    cosine_finite (q := 0) (by decide +kernel)
  have sf (_ : Nat) (_ : True) : ∃ sign magnitude, Sine.decode = .finite sign magnitude :=
    sine_finite (q := 0) (by decide +kernel)
  obtain ⟨a, numericQuery, qWords, _⟩ := QueryHeadRun.Query.execute rest Bool.false (relabel names.symm s)
    (source_memory (names := names) rfl query) (fun _ => Cosine) (fun _ => Sine)
    (source_memory (names := names) rfl cos) (source_memory (names := names) rfl sin)
    (fun i _ => cf i trivial) (fun i _ => sf i trivial)
  let b := relabel names a
  have sharedQuery := local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.Query.transport M s a numericQuery
  have runQuery : Trace M limits (slice targetBody 250 35) s b :=
    pin ⟨sharedQuery.ran, trace M sharedLimits limits _ (query_bounded M) _ sharedQuery.safe⟩ query_source
  obtain ⟨t, numericKey, kWords, _⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceKeyRotation.execute
    rest Bool.false (relabel names.symm b)
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) key)) (fun _ => Cosine) (fun _ => Sine)
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) cos))
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) sin))
    (fun i _ => cf i trivial) (fun i _ => sf i trivial)
  have runKey := key_transport M b t numericKey
  have carried : HeadZeros b "candidate_vcat_4" 8192 64 := by
    intro head lane
    obtain ⟨sign, word⟩ := qWords head lane
    exact ⟨sign, (relabel_mem names a "vcat_5" _).trans word⟩
  refine ⟨relabel names t, pin (runQuery.concat runKey) layout, ?_, ?_⟩
  · intro head lane
    obtain ⟨sign, word⟩ := carried head lane
    exact ⟨sign, (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved M
      "candidate_vcat_4" (head.val * 8192 + lane.val) _ (by decide +kernel) b _ runKey.ran).trans word⟩
  · intro i hi
    obtain ⟨sign, word⟩ := kWords i hi
    exact ⟨sign, (relabel_mem names t "vcat_6" i).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateRotation

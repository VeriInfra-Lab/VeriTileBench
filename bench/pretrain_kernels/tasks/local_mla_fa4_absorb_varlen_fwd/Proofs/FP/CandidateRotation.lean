import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotationSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotationSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.QueryHeadRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateRotation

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
open CandidateRotationSource (slice targetBody limits names)
open QueryHeadWords (HeadZeros)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 12500000

abbrev Cosine := FP.cast .bf16 .ieeeValue (cosine zero32)
abbrev Sine := FP.cast .bf16 .ieeeValue (sine zero32)

private theorem layout :
    slice targetBody 250 35 ++ slice targetBody 285 35 = slice targetBody 250 70 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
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
  have runQuery := CandidateRotationSource.Query.transport M s a numericQuery
  obtain ⟨t, numericKey, kWords, _⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceRotationRun.Key.execute
    rest Bool.false (relabel names.symm b)
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) key)) (fun _ => Cosine) (fun _ => Sine)
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) cos))
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) sin))
    (fun i _ => cf i trivial) (fun i _ => sf i trivial)
  have runKey := CandidateRotationSource.Key.transport M b t numericKey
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateRotation

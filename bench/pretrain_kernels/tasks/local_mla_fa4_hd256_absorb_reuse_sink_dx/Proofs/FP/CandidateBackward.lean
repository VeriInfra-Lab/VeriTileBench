import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseMidSource.FirstGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.SecondGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardAfterCast

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateBackward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_hd256_absorb_sink_wgrad
open CandidateForward (keep Normalizers)
open ReuseTailSource (targetBody donorBody limits former slice)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8500000

private abbrev donorNames := local_mla_fa4_hd256_absorb_dx.CandidateBackwardSource.names

def names : Sequence → Renaming
  | .first => ReuseMidSource.names
  | .second => ReuseTailSource.names

def donorOffset : Sequence → Nat
  | .first => 451
  | .second => 574

def offset : Sequence → Nat
  | .first => 543
  | .second => 666

private theorem block (M : Algebra Word) (seq : Sequence) (s t : State Word)
    (ran : Trace M former (slice donorBody (donorOffset seq) 98) (relabel (names seq).symm s) t) :
    Trace M limits (slice targetBody (offset seq) 98) s (relabel (names seq) t) := by
  cases seq
  · exact ReuseMidSource.FirstGradient.transport M s t ran
  · exact ReuseTailSource.SecondGradient.transport M s t ran

private theorem pull {s : State Word} {seq : Sequence} {old intermediate actual : RegionName}
    {n : Nat} {word : Nat → Cell Word}
    (inner : donorNames.regions old = intermediate)
    (outer : (names seq).regions intermediate = actual) (data : MemoryAs s actual n word) :
    MemoryAs (relabel donorNames.symm (relabel (names seq).symm s)) old n word :=
  source_memory (names := donorNames) inner (source_memory (names := names seq) outer data)

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels.candidate in
theorem execute_prepared (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateCasts.Outputs seq s) (lse : Normalizers s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 98) s (relabel (names seq) t) ∧
      CandidateBackwardPass.Ready seq t := by
  let seed := relabel (names seq).symm s
  have words : CandidateGradientCastPass.Output seq (relabel donorNames.symm seed) :=
    ⟨pull (seq := seq) (old := CandidateGradientCastPass.port seq .query)
        (intermediate := donorNames.regions (CandidateGradientCastPass.port seq .query))
        (actual := CandidateCasts.queryPort seq) rfl (by cases seq <;> decide +kernel) casts.query,
      pull (seq := seq) (old := CandidateGradientCastPass.port seq .key)
        (intermediate := donorNames.regions (CandidateGradientCastPass.port seq .key))
        (actual := CandidateCasts.keyPort seq) rfl (by cases seq <;> decide +kernel) casts.key,
      pull (seq := seq) (old := CandidateGradientCastPass.port seq .value)
        (intermediate := donorNames.regions (CandidateGradientCastPass.port seq .value))
        (actual := CandidateCasts.valuePort seq) rfl (by cases seq <;> decide +kernel) casts.value,
      pull (seq := seq) (old := CandidateGradientCastPass.port seq .upstream)
        (intermediate := donorNames.regions (CandidateGradientCastPass.port seq .upstream))
        (actual := CandidateCasts.upstreamPort seq) rfl (by cases seq <;> decide +kernel) casts.upstream,
      pull (seq := seq) (old := CandidateGradientCastPass.port seq .output)
        (intermediate := donorNames.regions (CandidateGradientCastPass.port seq .output))
        (actual := CandidateCasts.outputPort seq) rfl (by cases seq <;> decide +kernel) casts.output⟩
  have normalizers := CandidateGradientNormalizeWords.normalizers (relabel donorNames.symm seed)
    (pull (seq := seq) (old := "candidate_vcat_10") (intermediate := "candidate_vcat_6")
      (actual := "candidate_vcat_5") (by decide +kernel)
      (by cases seq <;> decide +kernel) lse)
  obtain ⟨t, ran, gradients⟩ := CandidateBackwardAfterCast.execute rest seq seed words normalizers
  have localRun : Trace (backend rest) former (slice donorBody (donorOffset seq) 98) seed t := by
    cases seq <;> exact ran
  exact ⟨t, block (backend rest) seq s t localRun, gradients⟩

private theorem layout (seq : Sequence) :
    slice targetBody (CandidateCasts.start seq) 25 ++ slice targetBody (offset seq) 98 =
      slice targetBody (CandidateCasts.start seq) 123 := by cases seq <;> rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (castInputs : CandidateCasts.Inputs s) (lse : Normalizers s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (CandidateCasts.start seq) 123)
      s (relabel (names seq) t) ∧ CandidateBackwardPass.Ready seq t := by
  obtain ⟨a, widened, words⟩ := CandidateCasts.execute rest seq s castInputs
  obtain ⟨t, executed, gradients⟩ := execute_prepared rest seq a words
    (keep widened (by cases seq <;> decide +kernel) lse)
  exact ⟨t, pin (widened.concat executed) (layout seq), gradients⟩

#axiomsClean execute_prepared
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateBackward

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScoreSource.Part0
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScoreSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScoreSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScoreSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScoreSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScoreSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.ReferenceScores
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp witnessRest)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open ReferenceScoreSource (names former limits slice donorBody targetBody)
noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 18000000
abbrev backend (rest : Algebra Word) := local_mla_fa4_te_rope_absorb_fwd.ProjectionRun.backend (withKeyWidth rest)

private theorem numerical (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) former (donorBody.take 382) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let profile := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withKeyWidth rest)
  let M := witnessRest profile
  obtain ⟨a, front, ports⟩ := local_mla_fa4_te_rope_absorb_fwd.OriginalConcatRun.execute rest s input
  obtain ⟨b, dot, first⟩ := local_mla_fa4_te_rope_absorb_fwd.OriginalDotReadback.execute M a ports.query ports.key
  have mask := fun i hi => (preserved (backend rest) "vmasked_fill" i _ (by decide +kernel) _ _ dot.ran).trans (ports.projected.mask i hi)
  obtain ⟨t, logits, nan⟩ := local_mla_fa4_te_rope_absorb_fwd.OriginalLogitRun.execute profile b first mask
  exact ⟨t, pin (front.concat (dot.concat logits)) (by rfl), nan 0 (by decide)⟩

private theorem donorBody_layout : slice donorBody 0 80 ++ (slice donorBody 80 69 ++ (slice donorBody 149 72 ++ (slice donorBody 221 51 ++ (slice donorBody 272 80 ++ (slice donorBody 352 30))))) = donorBody.take 382 := rfl
private theorem targetBody_layout : slice targetBody 0 80 ++ (slice targetBody 80 69 ++ (slice targetBody 149 72 ++ (slice targetBody 221 51 ++ (slice targetBody 272 80 ++ (slice targetBody 352 30))))) = targetBody.take 382 := rfl
private theorem binding : ProgramCorrespondence names (donorBody.take 382) (targetBody.take 382) :=
  donorBody_layout ▸ targetBody_layout ▸ (ReferenceScoreSource.join ReferenceScoreSource.Part0.correspondence (ReferenceScoreSource.join ReferenceScoreSource.Part1.correspondence (ReferenceScoreSource.join ReferenceScoreSource.Part2.correspondence (ReferenceScoreSource.join ReferenceScoreSource.Part3.correspondence (ReferenceScoreSource.join ReferenceScoreSource.Part4.correspondence ReferenceScoreSource.Part5.correspondence)))))
private theorem bounded (M : Algebra Word) : FP.AbsorbCandidateBounds.Transfers M former (sourceBounds names limits) (donorBody.take 382) :=
  donorBody_layout ▸ (FP.AbsorbCandidateBounds.append (ReferenceScoreSource.Part0.bounded M) (FP.AbsorbCandidateBounds.append (ReferenceScoreSource.Part1.bounded M) (FP.AbsorbCandidateBounds.append (ReferenceScoreSource.Part2.bounded M) (FP.AbsorbCandidateBounds.append (ReferenceScoreSource.Part3.bounded M) (FP.AbsorbCandidateBounds.append (ReferenceScoreSource.Part4.bounded M) (ReferenceScoreSource.Part5.bounded M))))))

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) limits (targetBody.take 382) (job.initial WitnessInput.sample) t ∧
      t.mem "vsoftmax" 0 = fp nan32 := by
  let s := job.initial WitnessInput.sample
  have inputs : Inputs s := by
    constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)
  have data : Inputs (relabel names.symm s) := by
    constructor
    · exact source_memory (names := names) (source := "parameter0") (target := "parameter0") (by decide +kernel) inputs.wq
    · exact source_memory (names := names) (source := "parameter1") (target := "parameter1") (by decide +kernel) inputs.gq
    · exact source_memory (names := names) (source := "parameter2") (target := "parameter2") (by decide +kernel) inputs.projQ
    · exact source_memory (names := names) (source := "parameter3") (target := "parameter3") (by decide +kernel) inputs.wk
    · exact source_memory (names := names) (source := "parameter4") (target := "parameter4") (by decide +kernel) inputs.gk
    · exact source_memory (names := names) (source := "parameter5") (target := "parameter5") (by decide +kernel) inputs.projK
    · exact source_memory (names := names) (source := "parameter6") (target := "parameter6") (by decide +kernel) inputs.wo
    · exact source_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) inputs.tokens
  obtain ⟨t, donor, word⟩ := numerical rest _ data
  have actual := ReferenceScoreSource.transfer (backend rest) _ _ s t binding (bounded _) donor
  have port : names.regions.symm "vsoftmax" = "vsoftmax" := by decide +kernel
  exact ⟨_, actual, (port ▸ relabel_mem names t "vsoftmax" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.ReferenceScores

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseNaNKeyPath
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateQueryTail
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseRotaryAdjoints

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateFinish

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open SparseReferenceFinish (backend)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 8500000

private abbrev body := CandidatePair.targetBody
private abbrev donor := CandidatePair.donorBody
private abbrev limits := BufferBounds.bounds
private abbrev former := CandidatePair.former
private abbrev slice (start n : Nat) := (donor.drop start).take n
private theorem layout : slice 811 84 ++ (slice 895 87 ++ slice 982 9) = slice 811 180 := rfl
private theorem tailDone : (body.drop 811).take 180 = body.drop 811 := rfl

attribute [local irreducible] relabel in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf nan16 := by
  let args := withBf16Add (withBf16Negate (withLiterals rest))
  obtain ⟨a, front, grad⟩ := SparseRotaryAdjoints.candidate (withLiterals rest) s input dy
  have snapshot := SparseSavedReadback.before_tail args .candidate s a input front
  let names := CandidatePair.names
  let seed := relabel names.symm a
  have atSeed : SparseSavedReadback.Snapshot "candidate_" seed := by
    intro p
    exact source_memory (names := names) (by cases p <;> decide +kernel) (snapshot p)
  have heads : MemoryAs seed "candidate_vadd_14" 131072 (fun i => bf (SparseCandidateLatentDot.resultWord (i / 512))) :=
    source_memory (names := names) (by decide +kernel) grad.heads
  have query : MemoryAs seed "candidate_vcat_11" 393216 (fun _ => bf plus16) :=
    source_memory (names := names) (by decide +kernel) grad.query
  obtain ⟨b, keyRun, key⟩ := SparseNaNKeyPath.execute rest seed (heads 0 (by decide))
  have savedAtB : SparseSavedReadback.Snapshot "candidate_" b := by
    intro p i hi
    exact (preserved (backend rest) _ i _ (by cases p <;> decide +kernel) seed b keyRun.ran).trans (atSeed p i hi)
  obtain ⟨c, queryRun⟩ := SparseCandidateQueryTail.execute rest b (SparseSavedReadback.toDonor savedAtB)
    (fun i hi => (preserved (backend rest) "candidate_vcat_11" i _ (by decide +kernel) seed b keyRun.ran).trans (query i hi))
  have keyWord := (preserved (backend rest) "candidate_vmm_9" 0 _ (by decide +kernel) b c queryRun.ran).trans key
  obtain ⟨u, wide, output⟩ := SparseCandidateOutput.candidate (withBf16Negate (withLiterals rest)) c keyWord
  have wideRun : Trace (backend rest) local_mla_fa4_absorb_dx.CandidateRmsSource.former
      (local_mla_fa4_absorb_dx.CandidateRmsSource.donor.drop 982) c u :=
    Eq.mpr (congrArg (fun M => Trace M local_mla_fa4_absorb_dx.CandidateRmsSource.former
      (local_mla_fa4_absorb_dx.CandidateRmsSource.donor.drop 982) c u)
      (local_mla_fa4_hd256_absorb_dx.BackendAgreement.gradient_model rest)) wide
  have trim : local_mla_fa4_absorb_dx.CandidateRmsSource.donor.drop 982 =
      (local_mla_fa4_absorb_dx.CandidateRmsSource.donor.drop 982).take 9 := rfl
  have write := local_mla_fa4_absorb_dx.CandidateRmsSource.Write.transfer (backend rest) c u (pin wideRun trim)
  have traced := pin (keyRun.concat (queryRun.concat write)) layout
  have actual := SparseTraceSlice.transfer (backend rest) CandidatePair.correspondence (CandidatePair.bounded _)
    811 180 a u traced
  have atOut : names.regions ("out" : RegionName) = "out" := by decide +kernel
  have read : (relabel names u).mem "out" 0 = bf nan16 := by
    rw [← atOut, relabel_mem]
    exact output
  exact ⟨relabel names u, concatenate_tail (body := body) (offset := 811) front (pin actual tailDone), read⟩

#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateFinish

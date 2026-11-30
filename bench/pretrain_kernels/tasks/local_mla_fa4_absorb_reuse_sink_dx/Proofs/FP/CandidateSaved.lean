import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.SavedSource.Stage00
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.SavedSource.Stage01
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.SavedSource.Stage02
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSaved

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateSaved

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open SavedSource (slice donorBody targetBody former limits)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 8500000

abbrev fields := local_mla_fa4_absorb_sink_dx.CandidateSaved.fields
abbrev HeadWeights := local_mla_fa4_absorb_dx.CandidatePrelude.HeadWeights

private theorem layout (p : List ComputeStmt) :
    slice p 0 64 ++ (slice p 64 64 ++ slice p 128 53) = p.take 181 := by
  unfold slice
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 64) (j := 64), ← List.take_add, ← List.take_add]

private theorem source : donorBody.take 181 = targetBody.take 181 := rfl

attribute [local irreducible] Kernels.candidate in
theorem read (rest : Algebra Word) (s t : State Word) (inputs : Inputs s)
    (ran : Trace (backend rest) former (donorBody.take 181) s t) : fields t ∧ HeadWeights t := by
  let M := backend rest
  have capacity : Transfers M former limits (donorBody.take 181) := by
    rw [← layout donorBody]
    exact append (SavedSource.Stage00.bounded M) (append (SavedSource.Stage01.bounded M) (SavedSource.Stage02.bounded M))
  exact local_mla_fa4_absorb_sink_dx.CandidateSaved.read rest s t inputs
    (source ▸ (show Trace M limits (donorBody.take 181) s t from
      ⟨ran.ran, trace M former limits _ capacity s ran.safe⟩))

#axiomsClean read
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateSaved

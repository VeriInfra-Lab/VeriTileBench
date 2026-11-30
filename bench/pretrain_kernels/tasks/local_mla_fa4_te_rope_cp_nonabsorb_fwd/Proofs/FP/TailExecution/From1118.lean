import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice1020
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice1113

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From1118

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open ReferenceSource (limits)
open ProjectionSource (body)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 16000000

theorem execute (M : Algebra Word) (s0 : State Word) :
    ∃ t, Trace (model M) limits (slice body 1118 9) s0 t := by
  obtain ⟨s1, run0⟩ := Matrix.Slice1020.At1118.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice1113.At1122.execute M s1
  have joined1 := next 1118 4 5 run0 run1
  exact ⟨s2, joined1⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From1118

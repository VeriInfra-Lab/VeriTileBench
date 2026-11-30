import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice447
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice507
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice540

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From516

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
    ∃ t, Trace (model M) limits (slice body 516 33) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice507.At516.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice507.At520.execute M s1
  have joined1 := next 516 4 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice507.At524.execute M s2
  have joined2 := next 516 8 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice507.At529.execute M s3
  have joined3 := next 516 13 11 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice540.At540.execute M s4
  have joined4 := next 516 24 5 joined3 run4
  obtain ⟨s6, run5⟩ := Matrix.Slice447.At545.execute M s5
  have joined5 := next 516 29 4 joined4 run5
  exact ⟨s6, joined5⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From516

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From554
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From633
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From711
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From790
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From875
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From954
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From1033
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.From1118

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.Span554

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
    ∃ t, Trace (model M) limits (slice body 554 573) s0 t := by
  obtain ⟨s1, run0⟩ := From554.execute M s0
  obtain ⟨s2, run1⟩ := From633.execute M s1
  have joined1 := next 554 79 78 run0 run1
  obtain ⟨s3, run2⟩ := From711.execute M s2
  have joined2 := next 554 157 79 joined1 run2
  obtain ⟨s4, run3⟩ := From790.execute M s3
  have joined3 := next 554 236 85 joined2 run3
  obtain ⟨s5, run4⟩ := From875.execute M s4
  have joined4 := next 554 321 79 joined3 run4
  obtain ⟨s6, run5⟩ := From954.execute M s5
  have joined5 := next 554 400 79 joined4 run5
  obtain ⟨s7, run6⟩ := From1033.execute M s6
  have joined6 := next 554 479 85 joined5 run6
  obtain ⟨s8, run7⟩ := From1118.execute M s7
  have joined7 := next 554 564 9 joined6 run7
  exact ⟨s8, joined7⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.Span554

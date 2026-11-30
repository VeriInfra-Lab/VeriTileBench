import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From625
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From712
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From800
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From887
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From974
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From1062
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From1149
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From1236
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.From1324

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.Span625

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceSource (slice limits)
open ProjectionSource (body)
open CandidatePrefix (next)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 16000000

theorem execute (M : Algebra Word) (reuse : Bool) (s0 : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 625 786) s0 t := by
  obtain ⟨s1, run0⟩ := From625.execute M reuse s0
  obtain ⟨s2, run1⟩ := From712.execute M reuse s1
  have joined1 := next 625 87 88 run0 run1
  obtain ⟨s3, run2⟩ := From800.execute M reuse s2
  have joined2 := next 625 175 87 joined1 run2
  obtain ⟨s4, run3⟩ := From887.execute M reuse s3
  have joined3 := next 625 262 87 joined2 run3
  obtain ⟨s5, run4⟩ := From974.execute M reuse s4
  have joined4 := next 625 349 88 joined3 run4
  obtain ⟨s6, run5⟩ := From1062.execute M reuse s5
  have joined5 := next 625 437 87 joined4 run5
  obtain ⟨s7, run6⟩ := From1149.execute M reuse s6
  have joined6 := next 625 524 87 joined5 run6
  obtain ⟨s8, run7⟩ := From1236.execute M reuse s7
  have joined7 := next 625 611 88 joined6 run7
  obtain ⟨s9, run8⟩ := From1324.execute M reuse s8
  have joined8 := next 625 699 87 joined7 run8
  exact ⟨s9, joined8⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.Span625

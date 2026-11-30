import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice460
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice557
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice500
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice547
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice583

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From538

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 538 78) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice500.At538.execute M reuse s0
  obtain ⟨s2, run1⟩ := Matrix.Slice460.At543.execute M reuse s1
  have joined1 := next 538 5 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice547.At547.execute M reuse s2
  have joined2 := next 538 9 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice547.At552.execute M reuse s3
  have joined3 := next 538 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Matrix.Slice557.At557.execute M reuse s4
  have joined4 := next 538 19 8 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice547.At565.execute M reuse s5
  have joined5 := next 538 27 5 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice547.At570.execute M reuse s6
  have joined6 := next 538 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice547.At575.execute M reuse s7
  have joined7 := next 538 37 4 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice547.At579.execute M reuse s8
  have joined8 := next 538 41 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice583.At583.execute M reuse s9
  have joined9 := next 538 45 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice583.At587.execute M reuse s10
  have joined10 := next 538 49 5 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice583.At592.execute M reuse s11
  have joined11 := next 538 54 11 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice583.At603.execute M reuse s12
  have joined12 := next 538 65 5 joined11 run12
  obtain ⟨s14, run13⟩ := Matrix.Slice557.At608.execute M reuse s13
  have joined13 := next 538 70 8 joined12 run13
  exact ⟨s14, joined13⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From538

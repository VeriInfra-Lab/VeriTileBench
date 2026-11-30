import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice1049
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice915
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1016
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1057
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice974

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From974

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 974 88) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice974.At974.execute M reuse s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice974.At979.execute M reuse s1
  have joined1 := next 974 5 5 run0 run1
  obtain ⟨s3, run2⟩ := Matrix.Slice915.At984.execute M reuse s2
  have joined2 := next 974 10 4 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice974.At988.execute M reuse s3
  have joined3 := next 974 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice974.At993.execute M reuse s4
  have joined4 := next 974 19 5 joined3 run4
  obtain ⟨s6, run5⟩ := Matrix.Slice915.At998.execute M reuse s5
  have joined5 := next 974 24 8 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice974.At1006.execute M reuse s6
  have joined6 := next 974 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice974.At1011.execute M reuse s7
  have joined7 := next 974 37 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice1016.At1016.execute M reuse s8
  have joined8 := next 974 42 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice1016.At1020.execute M reuse s9
  have joined9 := next 974 46 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice1016.At1024.execute M reuse s10
  have joined10 := next 974 50 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice1016.At1028.execute M reuse s11
  have joined11 := next 974 54 5 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice1016.At1033.execute M reuse s12
  have joined12 := next 974 59 11 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice1016.At1044.execute M reuse s13
  have joined13 := next 974 70 5 joined12 run13
  obtain ⟨s15, run14⟩ := Matrix.Slice1049.At1049.execute M reuse s14
  have joined14 := next 974 75 8 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice1057.At1057.execute M reuse s15
  have joined15 := next 974 83 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From974

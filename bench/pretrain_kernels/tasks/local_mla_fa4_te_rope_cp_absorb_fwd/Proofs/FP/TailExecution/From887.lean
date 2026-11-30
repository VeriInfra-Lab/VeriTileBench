import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice870
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice915
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice891
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice933

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From887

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 887 87) s0 t := by
  obtain ⟨s1, run0⟩ := Matrix.Slice870.At887.execute M reuse s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice891.At891.execute M reuse s1
  have joined1 := next 887 4 5 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice891.At896.execute M reuse s2
  have joined2 := next 887 9 5 joined1 run2
  obtain ⟨s4, run3⟩ := Matrix.Slice870.At901.execute M reuse s3
  have joined3 := next 887 14 4 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice891.At905.execute M reuse s4
  have joined4 := next 887 18 5 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice891.At910.execute M reuse s5
  have joined5 := next 887 23 5 joined4 run5
  obtain ⟨s7, run6⟩ := Matrix.Slice915.At915.execute M reuse s6
  have joined6 := next 887 28 8 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice891.At923.execute M reuse s7
  have joined7 := next 887 36 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice891.At928.execute M reuse s8
  have joined8 := next 887 41 5 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice933.At933.execute M reuse s9
  have joined9 := next 887 46 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice933.At937.execute M reuse s10
  have joined10 := next 887 50 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice933.At941.execute M reuse s11
  have joined11 := next 887 54 4 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice933.At945.execute M reuse s12
  have joined12 := next 887 58 5 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice933.At950.execute M reuse s13
  have joined13 := next 887 63 11 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice933.At961.execute M reuse s14
  have joined14 := next 887 74 5 joined13 run14
  obtain ⟨s16, run15⟩ := Matrix.Slice915.At966.execute M reuse s15
  have joined15 := next 887 79 8 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From887

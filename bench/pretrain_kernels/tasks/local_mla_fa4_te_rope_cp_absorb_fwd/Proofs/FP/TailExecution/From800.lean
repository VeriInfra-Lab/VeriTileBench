import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice736
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice870
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice800
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice841

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From800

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 800 87) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice800.At800.execute M reuse s0
  obtain ⟨s2, run1⟩ := Matrix.Slice736.At805.execute M reuse s1
  have joined1 := next 800 5 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice800.At809.execute M reuse s2
  have joined2 := next 800 9 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice800.At814.execute M reuse s3
  have joined3 := next 800 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Matrix.Slice736.At819.execute M reuse s4
  have joined4 := next 800 19 8 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice800.At827.execute M reuse s5
  have joined5 := next 800 27 5 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice800.At832.execute M reuse s6
  have joined6 := next 800 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice800.At837.execute M reuse s7
  have joined7 := next 800 37 4 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice841.At841.execute M reuse s8
  have joined8 := next 800 41 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice841.At845.execute M reuse s9
  have joined9 := next 800 45 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice841.At849.execute M reuse s10
  have joined10 := next 800 49 5 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice841.At854.execute M reuse s11
  have joined11 := next 800 54 11 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice841.At865.execute M reuse s12
  have joined12 := next 800 65 5 joined11 run12
  obtain ⟨s14, run13⟩ := Matrix.Slice870.At870.execute M reuse s13
  have joined13 := next 800 70 8 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice841.At878.execute M reuse s14
  have joined14 := next 800 78 5 joined13 run14
  obtain ⟨s16, run15⟩ := Matrix.Slice870.At883.execute M reuse s15
  have joined15 := next 800 83 4 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From800

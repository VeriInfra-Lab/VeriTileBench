import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice639
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice736
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice675
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice717
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice758

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From712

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 712 88) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice675.At712.execute M reuse s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice717.At717.execute M reuse s1
  have joined1 := next 712 5 5 run0 run1
  obtain ⟨s3, run2⟩ := Matrix.Slice639.At722.execute M reuse s2
  have joined2 := next 712 10 4 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice717.At726.execute M reuse s3
  have joined3 := next 712 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice717.At731.execute M reuse s4
  have joined4 := next 712 19 5 joined3 run4
  obtain ⟨s6, run5⟩ := Matrix.Slice736.At736.execute M reuse s5
  have joined5 := next 712 24 8 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice717.At744.execute M reuse s6
  have joined6 := next 712 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice717.At749.execute M reuse s7
  have joined7 := next 712 37 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice717.At754.execute M reuse s8
  have joined8 := next 712 42 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice758.At758.execute M reuse s9
  have joined9 := next 712 46 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice758.At762.execute M reuse s10
  have joined10 := next 712 50 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice758.At766.execute M reuse s11
  have joined11 := next 712 54 5 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice758.At771.execute M reuse s12
  have joined12 := next 712 59 11 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice758.At782.execute M reuse s13
  have joined13 := next 712 70 5 joined12 run13
  obtain ⟨s15, run14⟩ := Matrix.Slice736.At787.execute M reuse s14
  have joined14 := next 712 75 8 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice758.At795.execute M reuse s15
  have joined15 := next 712 83 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From712

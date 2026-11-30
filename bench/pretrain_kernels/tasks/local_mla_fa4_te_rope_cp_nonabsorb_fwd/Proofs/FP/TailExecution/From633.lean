import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice638
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice619
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice655
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice698

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From633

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
    ∃ t, Trace (model M) limits (slice body 633 78) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice619.At633.execute M s0
  obtain ⟨s2, run1⟩ := Matrix.Slice638.At638.execute M s1
  have joined1 := next 633 5 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice619.At642.execute M s2
  have joined2 := next 633 9 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice619.At647.execute M s3
  have joined3 := next 633 14 4 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice619.At651.execute M s4
  have joined4 := next 633 18 4 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice655.At655.execute M s5
  have joined5 := next 633 22 4 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice655.At659.execute M s6
  have joined6 := next 633 26 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice655.At664.execute M s7
  have joined7 := next 633 31 11 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice655.At675.execute M s8
  have joined8 := next 633 42 5 joined7 run8
  obtain ⟨s10, run9⟩ := Matrix.Slice638.At680.execute M s9
  have joined9 := next 633 47 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice655.At684.execute M s10
  have joined10 := next 633 51 5 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice655.At689.execute M s11
  have joined11 := next 633 56 5 joined10 run11
  obtain ⟨s13, run12⟩ := Matrix.Slice638.At694.execute M s12
  have joined12 := next 633 61 4 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice698.At698.execute M s13
  have joined13 := next 633 65 5 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice698.At703.execute M s14
  have joined14 := next 633 70 4 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice698.At707.execute M s15
  have joined15 := next 633 74 4 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From633

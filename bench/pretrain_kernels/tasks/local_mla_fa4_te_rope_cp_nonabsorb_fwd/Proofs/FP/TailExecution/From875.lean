import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice829
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice936
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice846
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice889
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice922

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From875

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
    ∃ t, Trace (model M) limits (slice body 875 79) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice846.At875.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice846.At880.execute M s1
  have joined1 := next 875 5 5 run0 run1
  obtain ⟨s3, run2⟩ := Matrix.Slice829.At885.execute M s2
  have joined2 := next 875 10 4 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice889.At889.execute M s3
  have joined3 := next 875 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice889.At894.execute M s4
  have joined4 := next 875 19 4 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice889.At898.execute M s5
  have joined5 := next 875 23 4 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice889.At902.execute M s6
  have joined6 := next 875 27 4 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice889.At906.execute M s7
  have joined7 := next 875 31 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice889.At911.execute M s8
  have joined8 := next 875 36 11 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice922.At922.execute M s9
  have joined9 := next 875 47 5 joined8 run9
  obtain ⟨s11, run10⟩ := Matrix.Slice829.At927.execute M s10
  have joined10 := next 875 52 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice922.At931.execute M s11
  have joined11 := next 875 56 5 joined10 run11
  obtain ⟨s13, run12⟩ := Matrix.Slice936.At936.execute M s12
  have joined12 := next 875 61 4 joined11 run12
  obtain ⟨s14, run13⟩ := Matrix.Slice936.At940.execute M s13
  have joined13 := next 875 65 4 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice922.At944.execute M s14
  have joined14 := next 875 69 5 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice922.At949.execute M s15
  have joined15 := next 875 74 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From875

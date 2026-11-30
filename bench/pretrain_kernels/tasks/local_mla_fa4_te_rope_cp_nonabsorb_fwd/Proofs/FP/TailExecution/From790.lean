import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice745
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice829
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice777
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice810
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice846

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From790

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
    ∃ t, Trace (model M) limits (slice body 790 85) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice777.At790.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice777.At794.execute M s1
  have joined1 := next 790 4 5 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice777.At799.execute M s2
  have joined2 := next 790 9 11 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice810.At810.execute M s3
  have joined3 := next 790 20 5 joined2 run3
  obtain ⟨s5, run4⟩ := Matrix.Slice745.At815.execute M s4
  have joined4 := next 790 25 4 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice810.At819.execute M s5
  have joined5 := next 790 29 5 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice810.At824.execute M s6
  have joined6 := next 790 34 5 joined5 run6
  obtain ⟨s8, run7⟩ := Matrix.Slice829.At829.execute M s7
  have joined7 := next 790 39 4 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice810.At833.execute M s8
  have joined8 := next 790 43 5 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice810.At838.execute M s9
  have joined9 := next 790 48 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice810.At842.execute M s10
  have joined10 := next 790 52 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice846.At846.execute M s11
  have joined11 := next 790 56 4 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice846.At850.execute M s12
  have joined12 := next 790 60 5 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice846.At855.execute M s13
  have joined13 := next 790 65 11 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice846.At866.execute M s14
  have joined14 := next 790 76 5 joined13 run14
  obtain ⟨s16, run15⟩ := Matrix.Slice829.At871.execute M s15
  have joined15 := next 790 81 4 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From790

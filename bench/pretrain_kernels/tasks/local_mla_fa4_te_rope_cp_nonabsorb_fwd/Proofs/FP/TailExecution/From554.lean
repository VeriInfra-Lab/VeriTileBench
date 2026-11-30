import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice554
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice540
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice586
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice619

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From554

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
    ∃ t, Trace (model M) limits (slice body 554 79) s0 t := by
  obtain ⟨s1, run0⟩ := Matrix.Slice554.At554.execute M s0
  obtain ⟨s2, run1⟩ := Matrix.Slice554.At558.execute M s1
  have joined1 := next 554 4 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice540.At562.execute M s2
  have joined2 := next 554 8 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice540.At567.execute M s3
  have joined3 := next 554 13 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice540.At572.execute M s4
  have joined4 := next 554 18 5 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice540.At577.execute M s5
  have joined5 := next 554 23 5 joined4 run5
  obtain ⟨s7, run6⟩ := Matrix.Slice554.At582.execute M s6
  have joined6 := next 554 28 4 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice586.At586.execute M s7
  have joined7 := next 554 32 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice586.At591.execute M s8
  have joined8 := next 554 37 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice586.At595.execute M s9
  have joined9 := next 554 41 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice586.At599.execute M s10
  have joined10 := next 554 45 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice586.At603.execute M s11
  have joined11 := next 554 49 5 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice586.At608.execute M s12
  have joined12 := next 554 54 11 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice619.At619.execute M s13
  have joined13 := next 554 65 5 joined12 run13
  obtain ⟨s15, run14⟩ := Matrix.Slice554.At624.execute M s14
  have joined14 := next 554 70 4 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice619.At628.execute M s15
  have joined15 := next 554 74 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From554

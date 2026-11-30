import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice447
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice428
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice464
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice507

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From437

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
    ∃ t, Trace (model M) limits (slice body 437 79) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice428.At437.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice428.At442.execute M s1
  have joined1 := next 437 5 5 run0 run1
  obtain ⟨s3, run2⟩ := Matrix.Slice447.At447.execute M s2
  have joined2 := next 437 10 4 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice428.At451.execute M s3
  have joined3 := next 437 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice428.At456.execute M s4
  have joined4 := next 437 19 4 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice428.At460.execute M s5
  have joined5 := next 437 23 4 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice464.At464.execute M s6
  have joined6 := next 437 27 4 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice464.At468.execute M s7
  have joined7 := next 437 31 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice464.At473.execute M s8
  have joined8 := next 437 36 11 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice464.At484.execute M s9
  have joined9 := next 437 47 5 joined8 run9
  obtain ⟨s11, run10⟩ := Matrix.Slice447.At489.execute M s10
  have joined10 := next 437 52 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice464.At493.execute M s11
  have joined11 := next 437 56 5 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice464.At498.execute M s12
  have joined12 := next 437 61 5 joined11 run12
  obtain ⟨s14, run13⟩ := Matrix.Slice447.At503.execute M s13
  have joined13 := next 437 66 4 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice507.At507.execute M s14
  have joined14 := next 437 70 5 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice507.At512.execute M s15
  have joined15 := next 437 75 4 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From437

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice1020
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice1001
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice1037
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice1080
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice1113

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From1033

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
    ∃ t, Trace (model M) limits (slice body 1033 85) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice1001.At1033.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice1037.At1037.execute M s1
  have joined1 := next 1033 4 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice1037.At1041.execute M s2
  have joined2 := next 1033 8 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice1037.At1046.execute M s3
  have joined3 := next 1033 13 11 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice1037.At1057.execute M s4
  have joined4 := next 1033 24 5 joined3 run4
  obtain ⟨s6, run5⟩ := Matrix.Slice1020.At1062.execute M s5
  have joined5 := next 1033 29 4 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice1037.At1066.execute M s6
  have joined6 := next 1033 33 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice1037.At1071.execute M s7
  have joined7 := next 1033 38 5 joined6 run7
  obtain ⟨s9, run8⟩ := Matrix.Slice1020.At1076.execute M s8
  have joined8 := next 1033 43 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice1080.At1080.execute M s9
  have joined9 := next 1033 47 5 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice1080.At1085.execute M s10
  have joined10 := next 1033 52 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice1080.At1089.execute M s11
  have joined11 := next 1033 56 4 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice1080.At1093.execute M s12
  have joined12 := next 1033 60 4 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice1080.At1097.execute M s13
  have joined13 := next 1033 64 5 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice1080.At1102.execute M s14
  have joined14 := next 1033 69 11 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice1113.At1113.execute M s15
  have joined15 := next 1033 80 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From1033

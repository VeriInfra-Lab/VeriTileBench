import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice638
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice745
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice698
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice731
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice777

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From711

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
    ∃ t, Trace (model M) limits (slice body 711 79) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice698.At711.execute M s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice698.At715.execute M s1
  have joined1 := next 711 4 5 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice698.At720.execute M s2
  have joined2 := next 711 9 11 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice731.At731.execute M s3
  have joined3 := next 711 20 5 joined2 run3
  obtain ⟨s5, run4⟩ := Matrix.Slice638.At736.execute M s4
  have joined4 := next 711 25 4 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice731.At740.execute M s5
  have joined5 := next 711 29 5 joined4 run5
  obtain ⟨s7, run6⟩ := Matrix.Slice745.At745.execute M s6
  have joined6 := next 711 34 4 joined5 run6
  obtain ⟨s8, run7⟩ := Matrix.Slice745.At749.execute M s7
  have joined7 := next 711 38 4 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice731.At753.execute M s8
  have joined8 := next 711 42 5 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice731.At758.execute M s9
  have joined9 := next 711 47 5 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice731.At763.execute M s10
  have joined10 := next 711 52 5 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice731.At768.execute M s11
  have joined11 := next 711 57 5 joined10 run11
  obtain ⟨s13, run12⟩ := Matrix.Slice745.At773.execute M s12
  have joined12 := next 711 62 4 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice777.At777.execute M s13
  have joined13 := next 711 66 5 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice777.At782.execute M s14
  have joined14 := next 711 71 4 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice777.At786.execute M s15
  have joined15 := next 711 75 4 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.TailExecution.From711

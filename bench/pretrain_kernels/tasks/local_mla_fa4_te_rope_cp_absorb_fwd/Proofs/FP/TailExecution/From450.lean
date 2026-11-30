import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice460
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice367
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice464
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice500

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From450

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 450 88) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice367.At450.execute M reuse s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice367.At455.execute M reuse s1
  have joined1 := next 450 5 5 run0 run1
  obtain ⟨s3, run2⟩ := Matrix.Slice460.At460.execute M reuse s2
  have joined2 := next 450 10 4 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice464.At464.execute M reuse s3
  have joined3 := next 450 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice464.At469.execute M reuse s4
  have joined4 := next 450 19 5 joined3 run4
  obtain ⟨s6, run5⟩ := Matrix.Slice460.At474.execute M reuse s5
  have joined5 := next 450 24 8 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice464.At482.execute M reuse s6
  have joined6 := next 450 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice464.At487.execute M reuse s7
  have joined7 := next 450 37 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice464.At492.execute M reuse s8
  have joined8 := next 450 42 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice464.At496.execute M reuse s9
  have joined9 := next 450 46 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice500.At500.execute M reuse s10
  have joined10 := next 450 50 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice500.At504.execute M reuse s11
  have joined11 := next 450 54 5 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice500.At509.execute M reuse s12
  have joined12 := next 450 59 11 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice500.At520.execute M reuse s13
  have joined13 := next 450 70 5 joined12 run13
  obtain ⟨s15, run14⟩ := Matrix.Slice460.At525.execute M reuse s14
  have joined14 := next 450 75 8 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice500.At533.execute M reuse s15
  have joined15 := next 450 83 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From450

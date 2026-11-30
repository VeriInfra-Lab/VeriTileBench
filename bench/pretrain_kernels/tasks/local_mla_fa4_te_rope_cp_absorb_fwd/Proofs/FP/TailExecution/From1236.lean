import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice1228
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1223
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1273
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1306

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From1236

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1236 88) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice1223.At1236.execute M reuse s0
  obtain ⟨s2, run1⟩ := Pointwise.Slice1223.At1241.execute M reuse s1
  have joined1 := next 1236 5 5 run0 run1
  obtain ⟨s3, run2⟩ := Matrix.Slice1228.At1246.execute M reuse s2
  have joined2 := next 1236 10 4 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice1223.At1250.execute M reuse s3
  have joined3 := next 1236 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Pointwise.Slice1223.At1255.execute M reuse s4
  have joined4 := next 1236 19 5 joined3 run4
  obtain ⟨s6, run5⟩ := Matrix.Slice1228.At1260.execute M reuse s5
  have joined5 := next 1236 24 8 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice1223.At1268.execute M reuse s6
  have joined6 := next 1236 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice1273.At1273.execute M reuse s7
  have joined7 := next 1236 37 5 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice1273.At1278.execute M reuse s8
  have joined8 := next 1236 42 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice1273.At1282.execute M reuse s9
  have joined9 := next 1236 46 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice1273.At1286.execute M reuse s10
  have joined10 := next 1236 50 4 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice1273.At1290.execute M reuse s11
  have joined11 := next 1236 54 5 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice1273.At1295.execute M reuse s12
  have joined12 := next 1236 59 11 joined11 run12
  obtain ⟨s14, run13⟩ := Pointwise.Slice1306.At1306.execute M reuse s13
  have joined13 := next 1236 70 5 joined12 run13
  obtain ⟨s15, run14⟩ := Matrix.Slice1228.At1311.execute M reuse s14
  have joined14 := next 1236 75 8 joined13 run14
  obtain ⟨s16, run15⟩ := Pointwise.Slice1306.At1319.execute M reuse s15
  have joined15 := next 1236 83 5 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From1236

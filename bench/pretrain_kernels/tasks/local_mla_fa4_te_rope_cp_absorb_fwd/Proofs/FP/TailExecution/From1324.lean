import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice1329
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1306
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1356
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1389

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From1324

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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1324 87) s0 t := by
  obtain ⟨s1, run0⟩ := Pointwise.Slice1306.At1324.execute M reuse s0
  obtain ⟨s2, run1⟩ := Matrix.Slice1329.At1329.execute M reuse s1
  have joined1 := next 1324 5 4 run0 run1
  obtain ⟨s3, run2⟩ := Pointwise.Slice1306.At1333.execute M reuse s2
  have joined2 := next 1324 9 5 joined1 run2
  obtain ⟨s4, run3⟩ := Pointwise.Slice1306.At1338.execute M reuse s3
  have joined3 := next 1324 14 5 joined2 run3
  obtain ⟨s5, run4⟩ := Matrix.Slice1329.At1343.execute M reuse s4
  have joined4 := next 1324 19 8 joined3 run4
  obtain ⟨s6, run5⟩ := Pointwise.Slice1306.At1351.execute M reuse s5
  have joined5 := next 1324 27 5 joined4 run5
  obtain ⟨s7, run6⟩ := Pointwise.Slice1356.At1356.execute M reuse s6
  have joined6 := next 1324 32 5 joined5 run6
  obtain ⟨s8, run7⟩ := Pointwise.Slice1356.At1361.execute M reuse s7
  have joined7 := next 1324 37 4 joined6 run7
  obtain ⟨s9, run8⟩ := Pointwise.Slice1356.At1365.execute M reuse s8
  have joined8 := next 1324 41 4 joined7 run8
  obtain ⟨s10, run9⟩ := Pointwise.Slice1356.At1369.execute M reuse s9
  have joined9 := next 1324 45 4 joined8 run9
  obtain ⟨s11, run10⟩ := Pointwise.Slice1356.At1373.execute M reuse s10
  have joined10 := next 1324 49 5 joined9 run10
  obtain ⟨s12, run11⟩ := Pointwise.Slice1356.At1378.execute M reuse s11
  have joined11 := next 1324 54 11 joined10 run11
  obtain ⟨s13, run12⟩ := Pointwise.Slice1389.At1389.execute M reuse s12
  have joined12 := next 1324 65 5 joined11 run12
  obtain ⟨s14, run13⟩ := Matrix.Slice1329.At1394.execute M reuse s13
  have joined13 := next 1324 70 8 joined12 run13
  obtain ⟨s15, run14⟩ := Pointwise.Slice1389.At1402.execute M reuse s14
  have joined14 := next 1324 78 5 joined13 run14
  obtain ⟨s16, run15⟩ := Matrix.Slice1329.At1407.execute M reuse s15
  have joined15 := next 1324 83 4 joined14 run15
  exact ⟨s16, joined15⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TailExecution.From1324

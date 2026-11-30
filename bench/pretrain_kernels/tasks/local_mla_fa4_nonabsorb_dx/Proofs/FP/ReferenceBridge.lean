import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceBridge.Matrix.Slice363
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice367
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice398
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice428

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceBridge
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open ReferenceForwardTransfer (newBody newBounds)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 19000000

theorem execute (M : Algebra Word) (s0 : State Word) (sum : ReferenceSum.Supports (model M)) :
    ∃ t, Trace (model M) newBounds (slice newBody 363 75) s0 t := by
  obtain ⟨s1, part0⟩ := Matrix.Slice363.At363.execute M s0
  obtain ⟨s2, part1⟩ := Pointwise.Slice367.At367.execute M s1 sum
  have trace1 := next 363 4 6 part0 part1
  obtain ⟨s3, part2⟩ := Pointwise.Slice367.At373.execute M s2
  have trace2 := next 363 10 5 trace1 part2
  obtain ⟨s4, part3⟩ := Pointwise.Slice367.At378.execute M s3
  have trace3 := next 363 15 5 trace2 part3
  obtain ⟨s5, part4⟩ := Pointwise.Slice367.At383.execute M s4
  have trace4 := next 363 20 5 trace3 part4
  obtain ⟨s6, part5⟩ := Pointwise.Slice367.At388.execute M s5
  have trace5 := next 363 25 5 trace4 part5
  obtain ⟨s7, part6⟩ := Pointwise.Slice367.At393.execute M s6
  have trace6 := next 363 30 5 trace5 part6
  obtain ⟨s8, part7⟩ := Pointwise.Slice398.At398.execute M s7
  have trace7 := next 363 35 5 trace6 part7
  obtain ⟨s9, part8⟩ := Pointwise.Slice398.At403.execute M s8
  have trace8 := next 363 40 5 trace7 part8
  obtain ⟨s10, part9⟩ := Pointwise.Slice398.At408.execute M s9
  have trace9 := next 363 45 5 trace8 part9
  obtain ⟨s11, part10⟩ := Pointwise.Slice398.At413.execute M s10
  have trace10 := next 363 50 5 trace9 part10
  obtain ⟨s12, part11⟩ := Pointwise.Slice398.At418.execute M s11
  have trace11 := next 363 55 5 trace10 part11
  obtain ⟨s13, part12⟩ := Pointwise.Slice398.At423.execute M s12
  have trace12 := next 363 60 5 trace11 part12
  obtain ⟨s14, part13⟩ := Pointwise.Slice428.At428.execute M s13
  have trace13 := next 363 65 5 trace12 part13
  obtain ⟨s15, part14⟩ := Pointwise.Slice428.At433.execute M s14
  have trace14 := next 363 70 5 trace13 part14
  exact ⟨s15, trace14⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceBridge

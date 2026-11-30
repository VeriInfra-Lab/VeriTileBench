import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FullTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FullAngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ParameterPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.SequenceIndices
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidateGeometry.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.Geometry
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp tokens model nan16 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open FiniteAngleCast (FiniteMemory)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
private abbrev part (body : List ComputeStmt) (start len : Nat) := (body.drop start).take len

theorem finite_keep {s t : State Word} {r : RegionName} {len : Nat} {M : Algebra Word} {code : List ComputeStmt}
    (run : Trace M bounds code s t) (free : code.all (avoids r) = Bool.true) (data : FiniteMemory s r len) :
    FiniteMemory t r len := by
  intro i live
  obtain ⟨v,cell,h⟩ := data i live
  exact ⟨v,(preserved M r i code free s t run.ran).trans cell,h⟩

private theorem move_angle {n : Renaming} {s : State Word} {src dst : RegionName} {len : Nat}
    (port : n.regions src = dst) (data : FiniteMemory s src len) : FiniteMemory (relabel n s) dst len := by
  intro i hi
  obtain ⟨v,atLane,finite⟩ := data i hi
  have h := relabel_mem n s src i
  rw [port] at h
  exact ⟨v,h.trans atLane,finite⟩

theorem original (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) bounds (part Kernels.original.surfaceBody 80 64) s t ∧
      FiniteMemory t "vto_copy_14" 18432 ∧ FiniteMemory t "vto_copy_15" 18432 := by
  let M := backend rest
  let pos := SequenceIndices.Position.evaluate M 288 s
  have positions : Trace M bounds (part Kernels.original.surfaceBody 80 4) s pos.val :=
    pin ⟨pos.property, SequenceIndices.Position.safe M 288 s bounds (by decide +kernel)⟩ SequenceIndices.Position.source
  obtain ⟨a, freq, words⟩ := FullAngleFrequency.numeric rest pos.val
  obtain ⟨t, angles, cos, sin⟩ := FullTrigonometry.execute rest a words
  exact ⟨t, pin (positions.concat (freq.concat angles)) (by rfl),cos,sin⟩

theorem candidate (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) bounds (part Kernels.candidate.surfaceBody 80 64) s t ∧
      FiniteMemory t "candidate_vto_copy_14" 18432 ∧ FiniteMemory t "candidate_vto_copy_15" 18432 := by
  let n := CandidateGeometry.names
  obtain ⟨t,ran,cos,sin⟩ := original rest (relabel n.symm s)
  exact ⟨_, CandidateGeometry.Block.transport _ s t ran, move_angle (n := n) (by decide +kernel) cos,
    move_angle (n := n) (by decide +kernel) sin⟩

theorem selection (M : Algebra Word) (s : State Word) :
    ∃ t, Trace M bounds (part Kernels.original.surfaceBody 182 4) s t ∧ t.mem "vcat_4" 64 = Cell.mk .int 192 := by
  let out := SequenceIndices.Selection.evaluate M 96 s
  exact ⟨out.val, pin ⟨out.property, SequenceIndices.Selection.safe M 96 s bounds (by decide +kernel)⟩
    SequenceIndices.Selection.source, SequenceIndices.Selection.selected M s⟩

#axiomsClean finite_keep
#axiomsClean original
#axiomsClean candidate
#axiomsClean selection

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.Geometry

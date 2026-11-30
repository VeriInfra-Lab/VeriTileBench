import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullGeometrySource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateTrigSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullAngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_fwd
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 3000000

private abbrev candidate := FullGeometrySource.donor
private abbrev caps := FullGeometrySource.former
private abbrev slice := FullGeometrySource.slice

theorem move_finite {s : State Word} {n : Renaming} {p q : RegionName} {length : Nat}
    (port : n.regions p = q) (words : FiniteMemory s p length) :
    FiniteMemory (relabel n s) q length := by
  intro i hi
  obtain ⟨word, read, finite⟩ := words i hi
  have h := relabel_mem n s p i
  rw [port] at h
  exact ⟨word, h.trans read, finite⟩

private theorem position_source :
    ProgramCorrespondence CandidateTrigSource.names (ReferencePosition.Index.code 128).surfaceBody
      (slice candidate 80 4) := by
  prove_gradient_correspondence

private theorem layout : slice candidate 80 4 ++ (slice candidate 84 25 ++ slice candidate 109 35) =
    slice candidate 80 64 := rfl

attribute [local irreducible] relabel in
private theorem geometry (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) caps (slice candidate 80 64) s t ∧
      FiniteMemory t "candidate_vto_copy_14" 8192 ∧ FiniteMemory t "candidate_vto_copy_15" 8192 := by
  let M := backend rest
  let n := CandidateTrigSource.names
  let pos := ReferencePosition.Index.evaluate M 128 (relabel n.symm s)
  let a := relabel n pos.val
  have position := position_source.transfer_trace M caps s pos.val pos.property
    (ReferencePosition.Index.safe M 128 _ (sourceBounds n caps) (by decide +kernel))
  obtain ⟨b, angles, input⟩ := FullAngleFrequency.candidate rest a
  have anglePort : n.regions "vmul_8" = "candidate_vmul_8" := by decide +kernel
  obtain ⟨t, rotate, cos, sin⟩ := FullTrigonometry.execute rest (relabel n.symm b)
    (source_memory (names := n) anglePort input)
  have last := CandidateTrigSource.Execute.transport M b t rotate
  have cosPort : n.regions "vto_copy_14" = "candidate_vto_copy_14" := by decide +kernel
  have sinPort : n.regions "vto_copy_15" = "candidate_vto_copy_15" := by decide +kernel
  exact ⟨relabel n t, pin (position.concat (angles.concat last)) layout, move_finite cosPort cos, move_finite sinPort sin⟩

theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) FullGeometrySource.limits (slice FullGeometrySource.target 75 64) s t ∧
      FiniteMemory t "candidate_vto_copy_14" 8192 ∧ FiniteMemory t "candidate_vto_copy_15" 8192 := by
  let n := FullGeometrySource.names
  obtain ⟨t, run, cos, sin⟩ := geometry rest (relabel n.symm s)
  have p : n.regions "candidate_vto_copy_14" = "candidate_vto_copy_14" := by decide +kernel
  have q : n.regions "candidate_vto_copy_15" = "candidate_vto_copy_15" := by decide +kernel
  exact ⟨relabel n t, FullGeometrySource.execute (backend rest) s t run, move_finite p cos, move_finite q sin⟩

#axiomsClean move_finite
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometry

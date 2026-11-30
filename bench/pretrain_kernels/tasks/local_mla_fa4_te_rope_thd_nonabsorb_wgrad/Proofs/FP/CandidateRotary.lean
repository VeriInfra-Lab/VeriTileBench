import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateRotaryKeySource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.RopeKeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.RopeGeometryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePacking

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf initialLatent headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 37500
set_option maxHeartbeats 3650000

private abbrev shifted := Bool.false
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (start count : Nat) := (body.drop start).take count

private theorem layout : chunk 186 100 ++ chunk 286 25 = chunk 186 125 := rfl

private theorem zero_at {s : State Word} {n : Renaming} {r p : RegionName} {count : Nat}
    (port : n.regions r = p) (data : ZeroMemory s r count) :
    ZeroMemory (relabel n s) p count := by
  intro i hi
  obtain ⟨sign, read⟩ := data i hi
  have cell := relabel_mem n s r i
  rw [port] at cell
  exact ⟨sign, cell.trans read⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    ∃ t, Trace (backend rest) caps (chunk 186 125) s t ∧
      ZeroMemory t "candidate_vadd_5" 65536 ∧ ZeroMemory t "candidate_vadd_6" 8192 := by
  let M := backend rest
  let n := CandidateAnglesSource.names
  let k := CandidateRotaryKeySource.names
  have rq : n.regions "candidate_vmm_1" = "candidate_vmm_1" := by decide +kernel
  obtain ⟨a, angles, data⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeGeometryWords.execute rest shifted (relabel n.symm s)
    (source_memory (names := n) rq query)
  let a' := relabel n a
  have checked := CandidateAnglesSource.execute M s a angles
  have readKey : k.regions "candidate_vmm_2" = "candidate_vmm_2" := by decide +kernel
  have firstCos : n.regions "candidate_vto_copy_26" = "candidate_vto_copy_27" := by decide +kernel
  have firstSin : n.regions "candidate_vto_copy_27" = "candidate_vto_copy_28" := by decide +kernel
  have secondCos : k.regions "candidate_vto_copy_26" = "candidate_vto_copy_27" := by decide +kernel
  have secondSin : k.regions "candidate_vto_copy_27" = "candidate_vto_copy_28" := by decide +kernel
  obtain ⟨t, rotation, kZero⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeKeyRun.Key.execute rest shifted (relabel k.symm a')
    (source_memory (names := k) readKey (keep checked (by decide +kernel) key))
    (local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeGeometryWords.cosine shifted) (local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeGeometryWords.sine shifted)
    (source_memory (names := k) secondCos (target_memory (names := n) firstCos data.cosines))
    (source_memory (names := k) secondSin (target_memory (names := n) firstSin data.sines))
    (fun i _ => local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeGeometryWords.cosine_finite shifted i)
    (fun i _ => local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeGeometryWords.sine_finite shifted i)
  have out := CandidateRotaryKeySource.Slice.execute M a' t rotation
  have queryPort : n.regions "candidate_vadd_5" = "candidate_vadd_5" := by decide +kernel
  have keyPort : k.regions "candidate_vadd_6" = "candidate_vadd_6" := by decide +kernel
  exact ⟨relabel k t, pin (checked.concat out) layout,
    zero_keep out (by decide +kernel) (zero_at queryPort data.qzeros), zero_at keyPort kZero⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateRotary

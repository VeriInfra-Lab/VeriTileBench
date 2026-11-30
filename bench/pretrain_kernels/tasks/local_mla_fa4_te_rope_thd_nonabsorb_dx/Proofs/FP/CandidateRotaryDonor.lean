import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateRotaryKeySource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.RopeKeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateTrigDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePacking

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateRotaryDonor

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf initialLatent headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep finite_keep)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 37500
set_option maxHeartbeats 3650000

private abbrev shifted := Bool.false
private abbrev body := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.BufferBounds.bounds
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

structure Coefficients (s : State Word) : Prop where
  queryCos : FiniteMemory s "candidate_vto_copy_25" 8192
  querySin : FiniteMemory s "candidate_vto_copy_26" 8192
  keyCos : FiniteMemory s "candidate_vto_copy_27" 8192
  keySin : FiniteMemory s "candidate_vto_copy_28" 8192

private theorem finite_target {s : State Word} {n : Renaming} {r p : RegionName}
    {words : Nat → FP.Value .bf16} (name : n.regions r = p)
    (read : MemoryAs s r 8192 (fun i => bf (words i)))
    (defined : ∀ i, ∃ sign magnitude, (words i).decode = .finite sign magnitude) :
    FiniteMemory (relabel n s) p 8192 :=
  fun i live => ⟨words i, target_memory (names := n) name read i live, defined i⟩

attribute [local irreducible] relabel local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    ∃ t, Trace (backend rest) caps (chunk 186 125) s t ∧
      ZeroMemory t "candidate_vadd_5" 65536 ∧ ZeroMemory t "candidate_vadd_6" 8192 ∧ Coefficients t := by
  let M := backend rest
  let n := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateAnglesSource.names
  let k := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateRotaryKeySource.names
  have rq : n.regions "candidate_vmm_1" = "candidate_vmm_1" := by decide +kernel
  obtain ⟨a, angles, data⟩ := local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.execute rest shifted (relabel n.symm s)
    (source_memory (names := n) rq query)
  let a' := relabel n a
  have checked := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateAnglesSource.execute M s a angles
  have readKey : k.regions "candidate_vmm_2" = "candidate_vmm_2" := by decide +kernel
  have firstCos : n.regions "candidate_vto_copy_26" = "candidate_vto_copy_27" := by decide +kernel
  have firstSin : n.regions "candidate_vto_copy_27" = "candidate_vto_copy_28" := by decide +kernel
  have secondCos : k.regions "candidate_vto_copy_26" = "candidate_vto_copy_27" := by decide +kernel
  have secondSin : k.regions "candidate_vto_copy_27" = "candidate_vto_copy_28" := by decide +kernel
  obtain ⟨t, rotation, kZero⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeKeyRun.Key.execute rest shifted (relabel k.symm a')
    (source_memory (names := k) readKey (keep checked (by decide +kernel) key))
    (local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.cosine shifted) (local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.sine shifted)
    (source_memory (names := k) secondCos (target_memory (names := n) firstCos data.cosines))
    (source_memory (names := k) secondSin (target_memory (names := n) firstSin data.sines))
    (fun i _ => local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.cosine_finite shifted i)
    (fun i _ => local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.sine_finite shifted i)
  have out := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateRotaryKeySource.Slice.execute M a' t rotation
  have queryPort : n.regions "candidate_vadd_5" = "candidate_vadd_5" := by decide +kernel
  have keyPort : k.regions "candidate_vadd_6" = "candidate_vadd_6" := by decide +kernel
  exact ⟨relabel k t, pin (checked.concat out) layout,
    zero_keep out (by decide +kernel) (zero_at queryPort data.qzeros), zero_at keyPort kZero,
    ⟨finite_keep out (by decide +kernel)
        (finite_target (n := n) (by decide +kernel) data.queryCos (local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.cosine_finite shifted)),
      finite_keep out (by decide +kernel)
        (finite_target (n := n) (by decide +kernel) data.querySin (local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.sine_finite shifted)),
      finite_keep out (by decide +kernel)
        (finite_target (n := n) firstCos data.cosines (local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.cosine_finite shifted)),
      finite_keep out (by decide +kernel)
        (finite_target (n := n) firstSin data.sines (local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor.sine_finite shifted))⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateRotaryDonor

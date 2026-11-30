import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidatePrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 25000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count
private abbrev chunk := slice body

private theorem layout : body.take 186 ++ chunk 186 125 = body.take 311 := rfl

private theorem input_at {s : State Word} (i : Inputs s) : Inputs (relabel CandidateProjectionSource.names.symm s) :=
  ⟨source_memory rfl i.wq, source_memory rfl i.gq, source_memory rfl i.projQ,
    source_memory rfl i.wk, source_memory rfl i.gk, source_memory rfl i.projK,
    source_memory rfl i.wo, source_memory rfl i.tokens⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps (body.take 311) s t ∧ local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result t ∧
      ZeroMemory t "candidate_vadd_5" 65536 ∧ ZeroMemory t "candidate_vadd_6" 8192 := by
  let M := backend rest
  let n := CandidateProjectionSource.names
  let r := CandidateRotationSource.names
  obtain ⟨a, prep, projected⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.execute rest (relabel n.symm s) (input_at input) divisor
  let a' := relabel n a
  have before := CandidateProjectionSource.execute M s a prep
  obtain ⟨b, rotated, q, k⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.FullRotaryPrefix.execute rest Bool.false (relabel r.symm a')
    (source_memory (names := r) rfl (target_memory (names := n) rfl projected.query))
    (source_memory (names := r) rfl (target_memory (names := n) rfl projected.latent))
  have rotation := CandidateRotationSource.execute M a' b rotated
  exact ⟨relabel r b, pin (before.concat rotation) layout,
    ⟨keep rotation (by decide +kernel) (target_memory (names := n) rfl projected.query),
      keep rotation (by decide +kernel) (target_memory (names := n) rfl projected.latent),
      keep rotation (by decide +kernel) (target_memory (names := n) rfl projected.normalized),
      keep rotation (by decide +kernel) (target_memory (names := n) rfl projected.keyHeads),
      keep rotation (by decide +kernel) (target_memory (names := n) rfl projected.outputWeight)⟩,
    zero_move (p := r) rfl q, zero_move (p := r) rfl k⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidatePrefix

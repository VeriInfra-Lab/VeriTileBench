import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateRotationSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidatePrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)

noncomputable section
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (c : List ComputeStmt) (start count : Nat) := (c.drop start).take count
private abbrev chunk := slice body

open local_mla_fa4_te_rope_thd_absorb_dx.CandidateSetup (Projected Saved project keep_projected keep_saved rename_finite)

private theorem partition : body.take 186 ++ chunk 186 125 = body.take 311 := rfl

private theorem input_view {s : State Word} (d : Inputs s) : Inputs (relabel CandidateProjectionSource.names.symm s) :=
  ⟨source_memory rfl d.wq, source_memory rfl d.gq, source_memory rfl d.projQ,
    source_memory rfl d.wk, source_memory rfl d.gk, source_memory rfl d.projK,
    source_memory rfl d.wo, source_memory rfl d.tokens⟩

private theorem projection_view {s : State Word} (data : Projected s) :
    Projected (relabel CandidateProjectionSource.names s) :=
  ⟨target_memory rfl data.query, target_memory rfl data.latent, target_memory rfl data.normalized,
    target_memory rfl data.keyHeads, target_memory rfl data.outputWeight⟩

private theorem saved_view {s : State Word} (data : Saved s) :
    Saved (relabel CandidateProjectionSource.names s) :=
  ⟨target_memory rfl data.queryInput, target_memory rfl data.queryNorm, target_memory rfl data.keyInput,
    target_memory rfl data.keyNorm, target_memory rfl data.queryGain, target_memory rfl data.keyGain,
    target_memory rfl data.queryWeight, target_memory rfl data.queryHeads, target_memory rfl data.keyWeight⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps (body.take 311) s t ∧ Projected t ∧ Saved t ∧
      ZeroMemory t "candidate_vadd_5" 65536 ∧ ZeroMemory t "candidate_vadd_6" 8192 ∧
      local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients.FiniteCoefficients t := by
  let M := backend rest
  let n := CandidateProjectionSource.names
  let rot := CandidateRotationSource.names
  obtain ⟨a, prep, p, saved⟩ := project rest (relabel n.symm s) (input_view input) divisor
  let a' := relabel n a
  have projected := projection_view p
  have first := CandidateProjectionSource.execute M s a prep
  obtain ⟨b, rr, q, k, coeff⟩ := local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients.execute rest Bool.false (relabel rot.symm a')
    (source_memory (names := rot) rfl projected.query) (source_memory (names := rot) rfl projected.latent)
  have rotation := CandidateRotationSource.execute M a' b rr
  have p' := keep_projected rotation projected (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel rot b, pin (first.concat rotation) partition, p',
    keep_saved rotation (saved_view saved) (by decide +kernel),
    zero_move (p := rot) rfl q, zero_move (p := rot) rfl k,
    ⟨rename_finite (n := rot) rfl coeff.queryCos, rename_finite (n := rot) rfl coeff.querySin,
      rename_finite (n := rot) rfl coeff.keyCos, rename_finite (n := rot) rfl coeff.keySin⟩⟩

#axiomsClean execute
end

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidatePrefix

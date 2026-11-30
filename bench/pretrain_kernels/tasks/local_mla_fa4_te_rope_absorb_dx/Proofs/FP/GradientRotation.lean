import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.BackwardHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.AngleEvidence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SignedRotationSource.Rotate
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRotationRun
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.GradientRotation
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)
open NumericalModel (model rotaryOperand)
open SignedRotationSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 12000000
private theorem finiteAt {s : State Word} {r u : RegionName} (same : names.regions r = u)
    (incoming : FiniteMemory s u 8192) : FiniteMemory (relabel names.symm s) r 8192 := by
  intro i hi
  obtain ⟨v, cell, bits⟩ := incoming i hi
  refine ⟨v, ?_, bits⟩
  change s.mem (names.regions r) i = _
  rw [same, cell]

private theorem zeroAt {s : State Word} {r u : RegionName} {n : Nat} (same : names.regions r = u)
    (incoming : ZeroMemory s r n) : ZeroMemory (relabel names s) u n := by
  intro i hi
  obtain ⟨sign, value⟩ := incoming i hi
  exact ⟨sign, (same ▸ relabel_mem names s r i).trans value⟩

theorem execute (rest : Algebra Word) (s : State Word) (fields : BackwardHeads.Result s) (table : FiniteCoefficients s) :
    ∃ t, Trace (model rest) limits (slice targetBody 751 75) s t ∧
      ZeroMemory t "candidate_vadd_16" 16384 ∧ ZeroMemory t "candidate_vcat_11" 393216 := by
  let a := relabel names.symm s
  have angles : FiniteCoefficients a :=
    ⟨finiteAt (by decide +kernel) table.queryCos, finiteAt (by decide +kernel) table.querySin,
      finiteAt (by decide +kernel) table.keyCos, finiteAt (by decide +kernel) table.keySin⟩
  obtain ⟨t, old, k, q⟩ := local_mla_fa4_te_rope_nonabsorb_dx.CandidateRotationRun.execute (withLog rest) a
    (source_memory (names := names) (by decide +kernel) fields.sum)
    (source_memory (names := names) (by decide +kernel) fields.query) angles
  exact ⟨_, SignedRotationSource.Rotate.transport (model rest) s t old, zeroAt (by decide +kernel) k,
    zeroAt (by decide +kernel) q⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.GradientRotation

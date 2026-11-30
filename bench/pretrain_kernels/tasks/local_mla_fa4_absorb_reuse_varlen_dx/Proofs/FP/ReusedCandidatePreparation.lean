import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Prefix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidatePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open CandidateTraceSource (names targetBody limits)
open local_mla_fa4_absorb_varlen_dx

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000

structure Prepared (s : State Word) : Prop where
  projections : FullCandidatePreparation.Prepared (relabel names.symm s)
  queryZero : ZeroMemory (relabel names.symm s) "candidate_vcat_4" 65536
  keyZero : ZeroMemory (relabel names.symm s) "candidate_vcat_5" 8192

private theorem source_read (s : State Word) (r : RegionName) (i : Nat)
    (fixed : names.regions r = r) :
    (relabel names.symm s).mem r i = s.mem r i := by
  change s.mem (names.regions r) i = s.mem r i
  rw [fixed]

private theorem on_prepared {s : State Word} (p : FullCandidatePreparation.Prepared s)
    (q : ZeroMemory s "candidate_vcat_4" 65536)
    (k : ZeroMemory s "candidate_vcat_5" 8192) : Prepared s := by
  have cell {r : RegionName} {n : Nat} {v : Nat → Cell Word}
      (h : names.regions r = r) (m : MemoryAs s r n v) :
      MemoryAs (relabel names.symm s) r n v :=
    source_memory (names := names) h m
  have finite {r : RegionName} {n : Nat} (h : names.regions r = r)
      (m : FiniteAngleCast.FiniteMemory s r n) :
      FiniteAngleCast.FiniteMemory (relabel names.symm s) r n := by
    intro i live
    obtain ⟨word, read, value⟩ := m i live
    exact ⟨word, (source_read s r i h).trans read, value⟩
  have zero {r : RegionName} {n : Nat} (h : names.regions r = r) (m : ZeroMemory s r n) :
      ZeroMemory (relabel names.symm s) r n := by
    intro i live
    obtain ⟨sign, read⟩ := m i live
    exact ⟨sign, (source_read s r i h).trans read⟩
  let v := p.saved
  refine ⟨⟨cell ?_ p.query, cell ?_ p.latent, cell ?_ p.normalized, cell ?_ p.keyHeads,
    cell ?_ p.outputWeight, finite ?_ p.cosine, finite ?_ p.sine, ⟨cell ?_ v.queryInput,
      cell ?_ v.queryNorm, cell ?_ v.keyInput, cell ?_ v.keyNorm, cell ?_ v.queryGain,
      cell ?_ v.keyGain, cell ?_ v.queryWeight, cell ?_ v.queryHeads, cell ?_ v.keyWeight⟩⟩,
    zero ?_ q, zero ?_ k⟩
  all_goals decide +kernel

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (data : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (targetBody.take 320) s t ∧ Prepared t := by
  obtain ⟨t, ran, projected, queryZero, keyZero⟩ := FullCandidatePreparation.execute rest s data divisor
  exact ⟨t, CandidateTraceSource.Prefix.transport (backend rest) ran,
    on_prepared projected queryZero keyZero⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidatePreparation

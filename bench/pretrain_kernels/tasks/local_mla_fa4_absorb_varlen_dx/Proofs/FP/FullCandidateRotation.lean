import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotationSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotationSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullCandidateRotation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource (slice targetBody limits names)
open FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 12500000

private theorem finite_source {s : State Word} {r dest : RegionName} {n : Nat}
    {mapping : Renaming} (mapped : mapping.regions r = dest) (h : FiniteMemory s dest n) :
    FiniteMemory (relabel mapping.symm s) r n := by
  intro i live
  obtain ⟨v, word, finite⟩ := h i live
  refine ⟨v, ?_, finite⟩
  change s.mem (mapping.regions r) i = _
  exact mapped.symm ▸ word

theorem finite_keep {A : Algebra Word} {caps : RegionName → Nat} {code : List ComputeStmt}
    {a b : State Word} {r : RegionName} {n : Nat} (trace : Trace A caps code a b)
    (frame : code.all (avoids r) = Bool.true) (incoming : FiniteMemory a r n) :
    FiniteMemory b r n := by
  intro i live
  obtain ⟨v, word, finite⟩ := incoming i live
  exact ⟨v, (preserved A r i code frame a b trace.ran).trans word, finite⟩

theorem zero_keep {A : Algebra Word} {caps : RegionName → Nat} {code : List ComputeStmt}
    {a b : State Word} {r : RegionName} {n : Nat} (trace : Trace A caps code a b)
    (frame : code.all (avoids r) = Bool.true) (incoming : ZeroMemory a r n) :
    ZeroMemory b r n := by
  intro i live
  obtain ⟨negative, word⟩ := incoming i live
  exact ⟨negative, (preserved A r i code frame a b trace.ran).trans word⟩

#axiomsClean finite_source
#axiomsClean finite_keep
#axiomsClean zero_keep

private theorem layout :
    slice targetBody 250 35 ++ slice targetBody 285 35 = slice targetBody 250 70 := rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (cos : FiniteMemory s "candidate_vto_copy_14" 8192)
    (sin : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (backend rest) limits (slice targetBody 250 70) s t ∧
      ZeroMemory t "candidate_vcat_4" 65536 ∧ ZeroMemory t "candidate_vcat_5" 8192 := by
  let M := backend rest
  obtain ⟨a, numericQuery, qWords, _⟩ := FullRotationRun.Query.execute rest Bool.false (relabel names.symm s)
    (source_memory (names := names) rfl query) (finite_source rfl cos) (finite_source rfl sin)
  let b := relabel names a
  have runQuery := local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.Query.transport M s a numericQuery
  obtain ⟨t, numericKey, kWords, _⟩ := FullRotationRun.Key.execute rest Bool.false (relabel names.symm b)
    (source_memory (names := names) rfl (keep runQuery (by decide +kernel) key))
    (finite_source rfl (finite_keep runQuery (by decide +kernel) cos))
    (finite_source rfl (finite_keep runQuery (by decide +kernel) sin))
  have runKey := local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.Key.transport M b t numericKey
  refine ⟨relabel names t, pin (runQuery.concat runKey) layout, ?_, ?_⟩
  · intro i live
    obtain ⟨sign, word⟩ := qWords i live
    have atB := (relabel_mem names a "vcat_5" i).trans word
    exact ⟨sign, (preserved M "candidate_vcat_4" i _ (by decide +kernel)
      b _ runKey.ran).trans atB⟩
  · intro i hi
    obtain ⟨sign, word⟩ := kWords i hi
    exact ⟨sign, (relabel_mem names t "vcat_6" i).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullCandidateRotation

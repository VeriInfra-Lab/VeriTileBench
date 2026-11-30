import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceHeadPack

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 10000000
attribute [local irreducible] Transfers

private abbrev oldBody := local_mla_fa4_absorb_varlen_dx.Kernels.original.surfaceBody
private abbrev oldBounds := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev limits := BufferBounds.bounds
private abbrev oldCode := (oldBody.drop 566).take 5
private abbrev newCode := (Kernels.original.surfaceBody.drop 456).take 5
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def registers : List (RegName × RegName) :=
  [("r110_z", "r88_z"), ("r88_z", "r110_z"),
   ("r110_value", "r88_value"), ("r88_value", "r110_value")]

private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), Equiv.refl _⟩

private theorem binding : ProgramCorrespondence names oldCode newCode := by
  prove_gradient_correspondence

private theorem capacity (r : RegionName) (member : r ∈ (["vbmm_2", "vbmm_4", "vcat_8"] : List RegionName)) :
    oldBounds r = sourceBounds names limits r := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide +kernel

private theorem onlyPack (M : Algebra Word) : Transfers M oldBounds (sourceBounds names limits) oldCode := by
  prove_bound_transfer capacity

private theorem splitSource :
    (oldBody.drop 566).take 18 = oldCode ++ (oldBody.drop 571).take 13 := rfl

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (incoming : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) limits newCode s t ∧ t.mem "vcat_8" 0 = nan := by
  let seed := relabel names.symm s
  obtain ⟨t, done⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety.joinHead rest seed
  obtain ⟨a, packed, _⟩ := split (pin done splitSource)
  have earlier : seed.mem "vbmm_4" 0 = nan :=
    (relabel_mem names.symm s "vbmm_4" 0).trans incoming
  have word := local_mla_fa4_absorb_varlen_dx.ReferenceDense.HeadPack.observe rest seed a packed.ran earlier
  have safe := trace (backend rest) oldBounds (sourceBounds names limits) _ (onlyPack (backend rest)) seed packed.safe
  exact ⟨relabel names a, binding.transfer_trace (backend rest) limits s a packed.ran safe,
    (relabel_mem names a "vcat_8" 0).trans word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceHeadPack

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.Geometry
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceMask

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferencePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry (narrow cosine sine)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 11000000

private abbrev code := (Kernels.original.surfaceBody.drop 144).take 38

private theorem retain {M : Algebra Word} {a b : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (walk : Trace M ProjectionPrefix.bounds code a b)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs a r n words) :
    MemoryAs b r n words :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)

theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend (GeometryBackend.geometricInput rest)) ProjectionPrefix.bounds
      (Kernels.original.surfaceBody.take 182) s t ∧
      ProjectionPrefix.Prepared "" t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow cosine)) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow sine)) ∧
      MemoryAs t "vwhere" 128 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨a, first, data, cosine, sine⟩ := Geometry.originalPrefix rest s input
  obtain ⟨t, mask, words⟩ := ReferenceMask.execute (GeometryBackend.geometricInput rest) a
  refine ⟨t, concatenate_prefix (body := Kernels.original.surfaceBody) (offset := 144)
    (count := 38) first mask, ?_, retain mask (by decide +kernel) cosine,
    retain mask (by decide +kernel) sine, words⟩
  exact ⟨retain mask (by decide +kernel) data.tokens,
    retain mask (by decide +kernel) data.queryWeights,
    retain mask (by decide +kernel) data.queryNorm,
    retain mask (by decide +kernel) data.queryHeads,
    retain mask (by decide +kernel) data.keyWeights,
    retain mask (by decide +kernel) data.keyNorm,
    retain mask (by decide +kernel) data.keyHeads,
    retain mask (by decide +kernel) data.outputWeights⟩

#axiomsClean retain
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferencePrefix

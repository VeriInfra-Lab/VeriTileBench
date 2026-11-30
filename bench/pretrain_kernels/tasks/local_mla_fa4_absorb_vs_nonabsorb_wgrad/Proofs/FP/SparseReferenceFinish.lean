import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceWeightDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePack.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePack.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePack.Add
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseFinalStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceFinish

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open SparseReferenceBackward (arithmetic backend)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 14000000
attribute [local irreducible] Kernels.original

private abbrev body := Kernels.original.surfaceBody
private abbrev slice (i n : Nat) := (body.drop i).take n
private abbrev limits := BufferBounds.bounds

private theorem adjacent (i a b : Nat) :
    slice i a ++ slice (i + a) b = slice i (a + b) := by
  simp only [slice, List.take_add, List.drop_drop]

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

theorem execute (rest : Algebra Word) (s : State Word) (input : SparseReferenceAttention.Ready s) :
    ∃ t, Trace (backend rest) limits (body.drop 386) s t ∧
      t.mem "out" 65536 = bf (FP.Value.ofBits .bf16 0x3f81) := by
  let M := withBf16Add (arithmetic rest)
  obtain ⟨a, backward, ready⟩ := SparseReferenceBackward.execute rest s input
  obtain ⟨b, valueDot, valueWord⟩ := SparseReferenceWeightDot.execute M .value a ready.values ready.latent
  obtain ⟨c, keyDot, _⟩ := SparseReferenceWeightDot.execute M .key b
    (retain valueDot (by decide +kernel) ready.values)
    (retain valueDot (by decide +kernel) ready.latent)
  have valueAfterKey : c.mem "vbmm_12" 0 = bf (FP.Value.ofBits .bf16 0x3f81) :=
    (preserved _ "vbmm_12" 0 _ (by decide +kernel) b c keyDot.ran).trans (valueWord rfl)
  obtain ⟨d, packedValue, foundValue⟩ := SparseReferencePack.Value.execute M c _ valueAfterKey
  obtain ⟨e, packedKey, foundKey⟩ := SparseReferencePack.Key.execute M d
  have valueAfterPack : e.mem "vslice_backward_4" 65536 = bf (FP.Value.ofBits .bf16 0x3f81) :=
    (preserved _ "vslice_backward_4" 65536 _ (by decide +kernel) d e packedKey.ran).trans foundValue
  obtain ⟨f, packed, observed⟩ := SparseReferencePack.Add.execute (arithmetic rest) e valueAfterPack foundKey
  obtain ⟨t, store, readback⟩ := SparseFinalStore.original (backend rest) f _ observed
  have layout : slice 386 114 ++ (slice 500 4 ++ (slice 504 4 ++ (slice 508 5 ++ (slice 513 5 ++
      (slice 518 5 ++ slice 523 4))))) = body.drop 386 := by
    rw [adjacent 518 5 4, adjacent 513 5 9, adjacent 508 5 14, adjacent 504 4 19, adjacent 500 4 23,
      adjacent 386 114 27]
    change (body.drop 386).take 141 = body.drop 386
    exact List.take_of_length_le (by decide +kernel)
  exact ⟨t, pin (backward.concat (valueDot.concat (keyDot.concat (packedValue.concat
    (packedKey.concat (packed.concat store)))))) layout, readback⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceFinish

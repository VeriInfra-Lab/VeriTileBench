import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Observations
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Caps

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section

def CandidateCopies (n : Nat) (s : State Word) : Prop :=
  ∀ i : Fin n, (s.mem "candidate_vto_copy_5" i.val).read .bf16=store16 minus16

def OriginalCopiesAt (n : Nat) (s : State Word) : Prop :=
  ∀ i : Fin n, (s.mem "vto_copy_5" i.val).read .bf16=store16 minus16

attribute [local irreducible] runCandidate3 in
theorem trace_candidate_copy (rest : Algebra Word) (b : RegionName→Nat)
    (n : Nat) (s : State Word) (input : SourceZero s)
    (cap : 524288≤b "input0") (out : n≤b "candidate_vto_copy_5") :
    ∃ t, Trace (model rest) b (widthCandidate3 n).surfaceBody s t ∧ CandidateCopies n t := by
  let t := runCandidate3 rest n s
  have writes : CandidateCopies n t.val := by
    intro i
    exact stored_bf16 (s:=t.val) (copyCandidate rest n s i input)
  exact ⟨t.val,⟨t.property,safeCandidate3 rest n s b cap out⟩,writes⟩

attribute [local irreducible] runOriginal3 in
theorem trace_original_copy (rest : Algebra Word) (b : RegionName→Nat)
    (n : Nat) (s : State Word) (input : SourceZero s)
    (cap : 524288≤b "input0") (out : n≤b "vto_copy_5") :
    ∃ t, Trace (model rest) b (widthOriginal3 n).surfaceBody s t ∧ OriginalCopiesAt n t ∧
      ∀ (r : RegionName) (i : Nat), r≠"vto_copy_5" → t.mem r i=s.mem r i := by
  let t := runOriginal3 rest n s
  have writes : OriginalCopiesAt n t.val := by
    intro i
    exact stored_bf16 (s:=t.val) (copyOriginal rest n s i input)
  exact ⟨t.val,⟨t.property,safeOriginal3 rest n s b cap out⟩,writes,
    fun r i away=>frameOriginal3 rest n s r i (Or.inl away)⟩

#axiomsClean trace_candidate_copy
#axiomsClean trace_original_copy
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

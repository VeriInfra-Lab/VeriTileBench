import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.NarrowBounded
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Prefix
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail7
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail8
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Safety1

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 negativeInput)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

def gatherCode : List ComputeStmt := stageCandidate10.surfaceBody ++ stageCandidate11.surfaceBody

attribute [local irreducible] runCandidate10 runCandidate11 in
theorem gatherWidths (rest : Algebra Word) (b : RegionName→Nat) (n m : Nat) (s : State Word)
    (sort : 32768 ≤ b "candidate_vsort_index") (weightSrc : 32768 ≤ b "candidate_vto_copy")
    (fit : n ≤ 32768) (weightOut : n ≤ b "candidate_vindex")
    (idx : 1536 ≤ b "candidate_vremainder") (data : 524288 ≤ b "candidate_vto_copy_1")
    (outCap : m ≤ b "candidate_vindex_select")
    (weights : RouteWeights s) (input : Activations s "candidate_vto_copy_1") :
    ∃ out, Trace (model rest) b
      ((widthCandidate10 n).surfaceBody ++ (widthCandidate11 m).surfaceBody) s out ∧
      (∀ i : Fin n, NarrowedWeight ((out.mem "candidate_vindex" i.val).read .bf16)) ∧
      (∀ i : Fin m, (out.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16) := by
  let w := runCandidate10 rest n s
  let x := runCandidate11 rest m w.val
  have wTrace : Trace (model rest) b (widthCandidate10 n).surfaceBody s w.val :=
    ⟨w.property,safeCandidate10 rest n s b sort weightSrc fit weightOut⟩
  have xTrace : Trace (model rest) b (widthCandidate11 m).surfaceBody w.val x.val :=
    ⟨x.property,safeCandidate11 rest m w.val b idx data outCap⟩
  have loaded (i : Fin 524288) : (w.val.mem "candidate_vto_copy_1" i.val).read .bf16=store16 minus16 := by
    rw [frameCandidate10 rest n s "candidate_vto_copy_1" i.val (Or.inl (by decide))]
    exact input i
  have tokens (i : Fin m) : (x.val.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16 :=
    cell_bf16 (readCandidate11 rest m w.val i (loaded ⟨_,tokenGatherAddress_bound w.val i.val⟩))
  refine ⟨x.val,wTrace.concat xTrace,?_,tokens⟩
  intro i
  rw [frameCandidate11 rest m w.val "candidate_vindex" i.val (Or.inl (by decide))]
  exact readCandidate10 rest n s i (weights ⟨_,weightGatherAddress_bound s i.val⟩)

theorem gather_inputs (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (weights : RouteWeights s) (input : Activations s "candidate_vto_copy_1") :
    ∃ out, Trace (model rest) b gatherCode s out ∧ SelectedWeights out ∧ SelectedTokens out := by
  simpa only [gatherCode, ←widthCandidate10_exact, ←widthCandidate11_exact, SelectedWeights, SelectedTokens] using
    gatherWidths rest b 1536 3145728 s c.sortedIndices c.narrowed (by decide) c.gatheredWeights
      c.tokenIndices c.cast c.gatheredTokens weights input

#axiomsClean gather_inputs
end
end VeriTile.Triton.FP.PermuteProbabilityPair

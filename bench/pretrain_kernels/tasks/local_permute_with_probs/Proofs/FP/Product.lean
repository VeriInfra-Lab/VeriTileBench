import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Routing
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.GatherBounded
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Safety2
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Accumulate

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 sample)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 15000000

def productCode : List ComputeStmt :=
  stageCandidate12.surfaceBody ++ stageCandidate13.surfaceBody ++ stageCandidate14.surfaceBody

def NegativeProducts (s : State Word) : Prop :=
  ∀ i : Fin 3145728, (s.mem "candidate_vmul" i.val).read .real=store32 negative32

attribute [local irreducible] runCandidate12 runCandidate13 runCandidate14 in
theorem weightWidths (rest : Algebra Word) (b : RegionName→Nat) (n m : Nat) (s : State Word)
    (tokensFit : 3145728 ≤ n) (weightsFit : 1536 ≤ m) (weightWidth : m ≤ 1536)
    (xSrc : 3145728 ≤ b "candidate_vindex_select") (xOut : n ≤ b "candidate_vto_copy_2")
    (wSrc : 1536 ≤ b "candidate_vindex") (wOut : m ≤ b "candidate_vto_copy_3")
    (dst : n ≤ b "candidate_vmul") (weights : SelectedWeights s) (tokens : SelectedTokens s) :
    ∃ out, Trace (model rest) b ((widthCandidate12 n).surfaceBody ++ (widthCandidate13 m).surfaceBody ++
      (widthCandidate14 n).surfaceBody) s out ∧
      (∀ i : Fin n, (out.mem "candidate_vmul" i.val).read .real=store32 negative32) := by
  let token := runCandidate12 rest n s
  let weight := runCandidate13 rest m token.val
  let mixed := runCandidate14 rest n weight.val
  have tokenTrace : Trace (model rest) b (widthCandidate12 n).surfaceBody s token.val :=
    ⟨token.property,safeCandidate12 rest n s b xSrc xOut⟩
  have weightTrace : Trace (model rest) b (widthCandidate13 m).surfaceBody token.val weight.val :=
    ⟨weight.property,safeCandidate13 rest m token.val b wSrc weightWidth wOut⟩
  have productTrace : Trace (model rest) b (widthCandidate14 n).surfaceBody weight.val mixed.val :=
    ⟨mixed.property,safeCandidate14 rest n weight.val b (tokensFit.trans xOut) (weightsFit.trans wOut) dst⟩
  have x (i : Fin n) : (weight.val.mem "candidate_vto_copy_2" i.val).read .real=store32 negative32 := by
    rw [frameCandidate13 rest m token.val "candidate_vto_copy_2" i.val (Or.inl (by decide))]
    exact cell_real (readCandidate12 rest n s i (tokens ⟨_,address_bound 1536 2048 i.val (by decide) (by decide)⟩))
  have w (i : Fin m) : WidenedWeight ((weight.val.mem "candidate_vto_copy_3" i.val).read .real) := by
    have previous : NarrowedWeight ((token.val.mem "candidate_vindex" i.val).read .bf16) := by
      rw [frameCandidate12 rest n s "candidate_vindex" i.val (Or.inl (by decide))]
      exact weights ⟨_,i.isLt.trans_le weightWidth⟩
    exact readCandidate13 rest m token.val i previous
  have sampled (i : Fin n) : (mixed.val.mem "candidate_vmul" i.val).read .real=store32 negative32 := by
    have j := (address_bound 1536 2048 i.val (by decide) (by decide)).trans_le tokensFit
    have routed : i.val/2048%1536<m := (Nat.mod_lt _ (by decide)).trans_le weightsFit
    exact cell_real (readCandidate14 rest n weight.val i (x ⟨_,j⟩) (w ⟨_,routed⟩))
  exact ⟨mixed.val,(tokenTrace.concat weightTrace).concat productTrace,sampled⟩

theorem weighted_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (weights : SelectedWeights s) (tokens : SelectedTokens s) :
    ∃ out, Trace (model rest) b productCode s out ∧ NegativeProducts out := by
  simpa only [productCode, ←widthCandidate12_exact, ←widthCandidate13_exact, ←widthCandidate14_exact,
    NegativeProducts] using
      weightWidths rest b 3145728 1536 s (by decide) (by decide) (by decide)
        c.gatheredTokens c.widenedTokens c.gatheredWeights c.widenedWeights c.weighted weights tokens

def returnCode : List ComputeStmt := stageCandidate16.surfaceBody ++ stageCandidate17.surfaceBody

attribute [local irreducible] runCandidate16 runCandidate17 in
theorem returnAt (rest : Algebra Word) (n : Nat) (positive : 0<n) (b : RegionName→Nat) (s : State Word)
    (inCap : 524288≤b "candidate_vscatter_add")
    (scratchRead : 524288≤b "candidate_vto_copy_4") (scratchWrite : n≤b "candidate_vto_copy_4")
    (outCap : n≤b "out") (word : s.mem "candidate_vscatter_add" 0=Cell.mk .real (store32 zero32)) :
    ∃ out, Trace (model rest) b ((widthCandidate16 n).surfaceBody ++ (widthCandidate17 n).surfaceBody) s out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  let mid := runCandidate16 rest n s
  let out := runCandidate17 rest n mid.val
  let i : Fin n := ⟨0,positive⟩
  have addr : address 256 2048 i.val=0 := by simp [address,i]
  have first : Trace (model rest) b (widthCandidate16 n).surfaceBody s mid.val :=
    ⟨mid.property,safeCandidate16 rest n s b inCap scratchWrite⟩
  have last : Trace (model rest) b (widthCandidate17 n).surfaceBody mid.val out.val :=
    ⟨out.property,safeCandidate17 rest n mid.val b scratchRead outCap⟩
  have read : (s.mem "candidate_vscatter_add" (address 256 2048 i.val)).read .real=store32 zero32 := by
    rw [addr]
    exact cell_real word
  have narrowed : (mid.val.mem "candidate_vto_copy_4" (address 256 2048 i.val)).read .bf16=store16 plus16 := by
    rw [addr]
    exact cell_bf16 (readCandidate16 rest n s i read)
  have final : out.val.mem "out" 0=Cell.mk .bf16 (store16 plus16) :=
    readCandidate17 rest n mid.val i narrowed
  exact ⟨out.val,first.concat last,final⟩

theorem return_word (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (word : s.mem "candidate_vscatter_add" 0=Cell.mk .real (store32 zero32)) :
    ∃ out, Trace (model rest) b returnCode s out ∧ out.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  simpa only [returnCode,widthCandidate16_exact,widthCandidate17_exact] using
    returnAt rest 524288 (by decide) b s c.accumulated c.narrowedOutput c.narrowedOutput c.output word

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_candidate (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ out, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_permute_with_probs.Kernels.candidate.surfaceBody sample out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨parts,t0,score,input⟩ := prepare_routes rest b c
  obtain ⟨prob,t1,weights,data⟩ := prepare_weights rest b c parts score input
  obtain ⟨converted,t2,w,x⟩ := narrow_inputs rest b c prob weights data
  obtain ⟨indices,t3,packedWeights,packedTokens⟩ := route_indices rest b c converted w x
  obtain ⟨gathered,t4,selectedWeights,selectedTokens⟩ := gather_inputs rest b c indices packedWeights packedTokens
  obtain ⟨mixed,t5,observed⟩ := weighted_tokens rest b c gathered selectedWeights selectedTokens
  obtain ⟨accumulated,t6,sign⟩ := scatter15Execution rest mixed b c.tokenIndices c.weighted observed c.accumulated
  obtain ⟨out,t7,checked⟩ := return_word rest b c accumulated (sign ⟨0,by decide⟩)
  refine ⟨out,?_,checked⟩
  have trace := t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat t7))))))
  simpa only [candidate_source,routeCode,weightsCode,prepareCode,indexCode,gatherCode,productCode,returnCode,List.append_assoc] using trace

#axiomsClean weighted_tokens
#axiomsClean return_word
#axiomsClean execute_candidate
end
end VeriTile.Triton.FP.PermuteProbabilityPair

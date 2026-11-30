import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Scores
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail1
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Routes
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Softmax
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Weights
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Safety0
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Data

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

structure Caps (b : RegionName→Nat) : Prop where
  source : 524288≤b "input0"
  scores : 32768≤b "parameter0"
  originalCast : 524288≤b "vto_copy_1"
  topValues : 1536≤b "candidate_vtopk_value"
  topIndices : 1536≤b "candidate_vtopk_index"
  route : 32768≤b "candidate_vscatter"
  softmax : 1536≤b "candidate_vsoftmax"
  routeWeights : 32768≤b "candidate_vscatter_1"
  narrowed : 32768≤b "candidate_vto_copy"
  cast : 524288≤b "candidate_vto_copy_1"
  sortedValues : 32768≤b "candidate_vsort_value"
  sortedIndices : 32768≤b "candidate_vsort_index"
  tokenIndices : 1536≤b "candidate_vremainder"
  gatheredWeights : 1536≤b "candidate_vindex"
  gatheredTokens : 3145728≤b "candidate_vindex_select"
  widenedTokens : 3145728≤b "candidate_vto_copy_2"
  widenedWeights : 1536≤b "candidate_vto_copy_3"
  weighted : 3145728≤b "candidate_vmul"
  accumulated : 524288≤b "candidate_vscatter_add"
  narrowedOutput : 524288≤b "candidate_vto_copy_4"
  output : 524288≤b "out"

def routeCode : List ComputeStmt := stageCandidate0.surfaceBody ++ stageCandidate1.surfaceBody ++ stageCandidate2.surfaceBody
def weightsCode : List ComputeStmt := stageCandidate3.surfaceBody ++ stageCandidate4.surfaceBody

theorem prepare_routes (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ out, Trace (model rest) b routeCode sample out ∧
      (∀ i, (out.mem "candidate_vtopk_value" i).read .real=store32 zero32) ∧
      (∀ i, (out.mem "input0" i).read .real=negativeInput) := by
  have score (i : Nat) : (sample.mem "parameter0" i).read .real=store32 zero32 := rfl
  have initial (i : Nat) : (sample.mem "candidate_vtopk_value" i).read .real=store32 zero32 := rfl
  obtain ⟨s0,t0,computed,f0⟩ := execute_uniform_scores rest sample b c.scores c.topValues score initial
  obtain ⟨s1,t1,f1⟩ := executeRank1 rest s0 b c.scores c.topIndices
  obtain ⟨s2,t2,f2⟩ := scatter2Execution rest s1 b c.topIndices c.route
  refine ⟨s2,t0.concat (t1.concat t2),?_,?_⟩
  · intro i
    rw [f2 "candidate_vtopk_value" i (Or.inl (by decide)),f1 "candidate_vtopk_value" i (Or.inl (by decide))]
    exact computed i
  · intro i
    rw [f2 "input0" i (Or.inl (by decide)),f1 "input0" i (Or.inl (by decide)),f0 "input0" i (by decide)]
    exact initialWord i

theorem cell_bf16 {s : State Word} {r : RegionName} {i : Nat} {w : Word}
    (written : s.mem r i=Cell.mk .bf16 w) : (s.mem r i).read .bf16=w := by
  rw [written]
  rfl

theorem cell_real {s : State Word} {r : RegionName} {i : Nat} {w : Word}
    (written : s.mem r i=Cell.mk .real w) : (s.mem r i).read .real=w := by
  rw [written]
  rfl

attribute [local irreducible] softmaxRun in
theorem prepare_weights (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (scores : ∀ i, (s.mem "candidate_vtopk_value" i).read .real=store32 zero32)
    (source : ∀ i, (s.mem "input0" i).read .real=negativeInput) :
    ∃ out, Trace (model rest) b weightsCode s out ∧
      (∀ i : Fin 32768, ProbabilityWord ((out.mem "candidate_vscatter_1" i.val).read .real)) ∧
      (∀ i, (out.mem "input0" i).read .real=negativeInput) := by
  let middle := softmaxRun rest 1536 s
  have ran : Trace (model rest) b stageCandidate3.surfaceBody s middle.val := by
    rw [← softmax_exact]
    exact ⟨middle.property,softmax_safe rest 1536 s b c.topValues c.softmax⟩
  have observed (i : Fin 1536) : (middle.val.mem "candidate_vsoftmax" i.val).read .real=store32 uniform32 :=
    cell_real (softmax_read rest 1536 s i scores)
  obtain ⟨out,tail,weights,frame⟩ := execute_weights rest middle.val b c.topIndices c.softmax c.routeWeights observed
  refine ⟨out,ran.concat tail,weights,?_⟩
  intro i
  rw [frame "input0" i (by decide),softmax_frame rest 1536 s "input0" i (Or.inl (by decide))]
  exact source i

attribute [local irreducible] runOriginal0 runOriginal1 in
theorem originalAt (rest : Algebra Word) (n : Nat) (positive : 0<n) (b : RegionName→Nat)
    (source : 524288≤b "input0") (scratch : 524288≤b "vto_copy_1") (scratchWrite : n≤b "vto_copy_1")
    (output : n≤b "out") :
    ∃ out, Trace (model rest) b ((widthOriginal0 n).surfaceBody ++ (widthOriginal1 n).surfaceBody) sample out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  let first := runOriginal0 rest n sample
  let last := runOriginal1 rest n first.val
  let selected : Fin n := ⟨0,positive⟩
  have offset : address 256 2048 selected.val=0 := by simp [address,selected]
  have left : Trace (model rest) b (widthOriginal0 n).surfaceBody sample first.val :=
    ⟨first.property,safeOriginal0 rest n sample b source scratchWrite⟩
  have right : Trace (model rest) b (widthOriginal1 n).surfaceBody first.val last.val :=
    ⟨last.property,safeOriginal1 rest n first.val b scratch output⟩
  have middle : (first.val.mem "vto_copy_1" (address 256 2048 selected.val)).read .bf16=store16 minus16 := by
    rw [offset]
    exact cell_bf16 (readOriginal0 rest n sample selected (initialWord _))
  have final : last.val.mem "out" 0=Cell.mk .bf16 (store16 minus16) :=
    readOriginal1 rest n first.val selected (store16 minus16) middle
  exact ⟨last.val,left.concat right,final⟩

theorem execute_original (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ out, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_permute_with_probs.Kernels.original.surfaceBody sample out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simpa only [original_source,widthOriginal0_exact,widthOriginal1_exact] using
    originalAt rest 524288 (by decide) b c.source c.originalCast c.originalCast c.output

#axiomsClean prepare_routes
#axiomsClean prepare_weights
#axiomsClean execute_original
end
end VeriTile.Triton.FP.PermuteProbabilityPair

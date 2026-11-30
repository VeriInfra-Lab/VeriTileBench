import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.NarrowBounded

namespace VeriTile.Triton.FP.PermuteProbabilityPair.SharedRoutes
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 17000000

structure RouteCaps (b : RegionName→Nat) : Prop where
  source : 524288≤b "input0"
  scores : 32768≤b "parameter0"
  topValues : 1536≤b "candidate_vtopk_value"
  topIndices : 1536≤b "candidate_vtopk_index"
  route : 32768≤b "candidate_vscatter"
  softmax : 1536≤b "candidate_vsoftmax"
  routeWeights : 32768≤b "candidate_vscatter_1"
  narrowed : 32768≤b "candidate_vto_copy"
  cast : 524288≤b "candidate_vto_copy_1"

def routeCode : List ComputeStmt := stageCandidate0.surfaceBody ++ stageCandidate1.surfaceBody ++ stageCandidate2.surfaceBody
def weightsCode : List ComputeStmt := stageCandidate3.surfaceBody ++ stageCandidate4.surfaceBody

theorem prepare_routes (rest : Algebra Word) (b : RegionName→Nat) (c : RouteCaps b) :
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
theorem prepare_weights (rest : Algebra Word) (b : RegionName→Nat) (c : RouteCaps b) (s : State Word)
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

def setupCode : List ComputeStmt := routeCode ++ weightsCode ++ prepareCode

theorem run_route_prefix (rest : Algebra Word) (b : RegionName→Nat) (c : RouteCaps b) :
    ∃ out, Trace (model rest) b setupCode sample out ∧ RouteWeights out ∧
      Activations out "candidate_vto_copy_1" := by
  obtain ⟨first,h0,score,raw⟩ := prepare_routes rest b c
  obtain ⟨second,h1,weights,source⟩ := prepare_weights rest b c first score raw
  have third : ∃ out, Trace (model rest) b prepareCode second out ∧ RouteWeights out ∧ Activations out "candidate_vto_copy_1" := by
    simpa only [prepareCode, ←widthCandidate5_exact, ←widthCandidate6_exact, RouteWeights, Activations] using
      narrowWidths rest b 32768 524288 c.routeWeights c.narrowed c.source c.cast second weights source
  obtain ⟨out,h2,w,x⟩ := third
  exact ⟨out,h0.concat (h1.concat h2),w,x⟩

#axiomsClean run_route_prefix
end
end VeriTile.Triton.FP.PermuteProbabilityPair.SharedRoutes

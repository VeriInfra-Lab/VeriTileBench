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

def Activations (s : State Word) (r : RegionName) : Prop :=
  ∀ i : Fin 524288, (s.mem r i.val).read .bf16=store16 minus16

def RouteWeights (s : State Word) : Prop :=
  ∀ i : Fin 32768, NarrowedWeight ((s.mem "candidate_vto_copy" i.val).read .bf16)

def SelectedWeights (s : State Word) : Prop :=
  ∀ i : Fin 1536, NarrowedWeight ((s.mem "candidate_vindex" i.val).read .bf16)

def SelectedTokens (s : State Word) : Prop :=
  ∀ i : Fin 3145728, (s.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16

def prepareCode : List ComputeStmt := stageCandidate5.surfaceBody ++ stageCandidate6.surfaceBody

theorem trace_result {M : Algebra Word} {b : RegionName→Nat} {s : State Word} {code : List ComputeStmt}
    (runResult : {t : State Word // run M code s=some t})
    (safe : Safety.traceSafeList M b code s) (post : State Word → Prop) (confirmed : post runResult.val) :
    ∃ t, Trace M b code s t ∧ post t := ⟨runResult.val,⟨runResult.property,safe⟩,confirmed⟩

attribute [local irreducible] runCandidate5 runCandidate6 in
theorem narrowWidths (rest : Algebra Word) (b : RegionName→Nat) (wCount xCount : Nat)
    (wSrc : 32768 ≤ b "candidate_vscatter_1") (wOut : wCount ≤ b "candidate_vto_copy")
    (xSrc : 524288 ≤ b "input0") (xOut : xCount ≤ b "candidate_vto_copy_1") (s : State Word)
    (weights : ∀ i : Fin 32768, ProbabilityWord ((s.mem "candidate_vscatter_1" i.val).read .real))
    (input : ∀ i, (s.mem "input0" i).read .real=negativeInput) :
    ∃ out, Trace (model rest) b
      ((widthCandidate5 wCount).surfaceBody ++ (widthCandidate6 xCount).surfaceBody) s out ∧
      (∀ i : Fin wCount, NarrowedWeight ((out.mem "candidate_vto_copy" i.val).read .bf16)) ∧
      (∀ i : Fin xCount, (out.mem "candidate_vto_copy_1" i.val).read .bf16=store16 minus16) := by
  let w := runCandidate5 rest wCount s
  let x := runCandidate6 rest xCount w.val
  have castW : Trace (model rest) b (widthCandidate5 wCount).surfaceBody s w.val :=
    ⟨w.property,safeCandidate5 rest wCount s b wSrc wOut⟩
  have castX : Trace (model rest) b (widthCandidate6 xCount).surfaceBody w.val x.val :=
    ⟨x.property,safeCandidate6 rest xCount w.val b xSrc xOut⟩
  have atInput (i : Nat) : (w.val.mem "input0" i).read .real=negativeInput := by
    rw [frameCandidate5 rest wCount s "input0" i (Or.inl (by decide))]
    exact input i
  have copied (i : Fin xCount) : (x.val.mem "candidate_vto_copy_1" i.val).read .bf16=store16 minus16 :=
    cell_bf16 (readCandidate6 rest xCount w.val i (atInput _))
  refine ⟨x.val,castW.concat castX,?_,copied⟩
  intro i
  rw [frameCandidate6 rest xCount w.val "candidate_vto_copy" i.val (Or.inl (by decide))]
  exact readCandidate5 rest wCount s i (weights ⟨_,address_bound 256 128 i.val (by decide) (by decide)⟩)

theorem narrow_inputs (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (weights : ∀ i : Fin 32768, ProbabilityWord ((s.mem "candidate_vscatter_1" i.val).read .real))
    (input : ∀ i, (s.mem "input0" i).read .real=negativeInput) :
    ∃ out, Trace (model rest) b prepareCode s out ∧ RouteWeights out ∧ Activations out "candidate_vto_copy_1" := by
  simpa only [prepareCode, ←widthCandidate5_exact, ←widthCandidate6_exact, RouteWeights, Activations] using
    narrowWidths rest b 32768 524288 c.routeWeights c.narrowed c.source c.cast s weights input

#axiomsClean narrow_inputs
end
end VeriTile.Triton.FP.PermuteProbabilityPair

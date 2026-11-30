import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail0

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

theorem publish_zero (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value) (i : Fin 1536)
    (scores : ∀ j, (s.mem "parameter0" j).read .real=store32 zero32) :
    (publish0Run rest s selected value ready).val.mem "candidate_vtopk_value" i.val=Cell.mk .real (store32 zero32) := by
  simp only [publish0Run]
  rw [PointwiseScratch.dense_at 1536 "candidate_vtopk_value" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,ofFloat,toFloat,id_eq,scores]
  rfl

attribute [local irreducible] rank0Start cut0Setup publish0Run in
theorem execute_uniform_scores (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "parameter0") (output : 1536≤b "candidate_vtopk_value")
    (scores : ∀ j, (s.mem "parameter0" j).read .real=store32 zero32)
    (unused : ∀ j, (s.mem "candidate_vtopk_value" j).read .real=store32 zero32) :
    ∃ out, Trace (model rest) b (stageCandidate0.surfaceBody) s out ∧
      (∀ j, (out.mem "candidate_vtopk_value" j).read .real=store32 zero32) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vtopk_value" → out.mem r j=s.mem r j := by
  let start := rank0Start rest s
  have first : Trace (model rest) b blockCandidate00 s start.val :=
    ⟨start.property,rank0StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,⟨values,rank,ready⟩,rankFrame⟩ := rank0Loop rest start.val b cap (rank0StartReady rest s)
  let pick := cut0Setup rest ranked values rank ready
  have picking : Trace (model rest) b blockCandidate01 ranked pick.val :=
    ⟨pick.property,cut0SetupSafe rest ranked values rank ready b⟩
  obtain ⟨counted,cutTrace,⟨selected,value,valid⟩,cutFrame⟩ := cut0Loop rest pick.val b
    (cut0SetupReady rest ranked values rank ready)
  let result := publish0Run rest counted selected value valid
  have publish : Trace (model rest) b blockCandidate02 counted result.val :=
    ⟨result.property,publish0Safe rest counted selected value valid b cap output⟩
  have initialFrame : start.val.mem=s.mem := by unfold start rank0Start; rfl
  have selectFrame : pick.val.mem=ranked.mem := by unfold pick cut0Setup; rfl
  have sameMem := cutFrame.trans (selectFrame.trans (rankFrame.trans initialFrame))
  have read (j : Nat) : (counted.mem "parameter0" j).read .real=store32 zero32 := by
    rw [sameMem]
    exact scores j
  refine ⟨result.val,?_,?_,?_⟩
  · simp only [piecesCandidate0,List.append_assoc]
    exact first.concat (rankTrace.concat (picking.concat (cutTrace.concat publish)))
  · intro j
    by_cases active : j<1536
    · have cell := publish_zero rest counted selected value valid ⟨j,active⟩ read
      rw [cell]
      rfl
    · rw [publish0Frame rest counted selected value valid "candidate_vtopk_value" j (Or.inr (Nat.le_of_not_lt active)),sameMem]
      exact unused j
  · intro r j other
    rw [publish0Frame rest counted selected value valid r j (Or.inl other),sameMem]

#axiomsClean publish_zero
#axiomsClean execute_uniform_scores
end
end VeriTile.Triton.FP.PermuteProbabilityPair

import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRestSources
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.ExpertCount
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.Normalizer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000

def written17 : RegionPair := ⟨"vsum_2", "candidate_vsum_2", 16⟩

theorem pairedStage17 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (inputA : 512 ≤ bounds "vbitwise_and") (inputB : 512 ≤ bounds "candidate_vmul")
    (outputA : 16 ≤ bounds written17.original) (outputB : 16 ≤ bounds written17.candidate)
    (same : ∀ i, i < 512 → s.mem "vbitwise_and" i = t.mem "candidate_vmul" i) :
    ∃ a b, StageResult (model rest) bounds StageSources.originalStages[17]!
      StageSources.candidateStages[17]! written17 s t a b := by
  obtain ⟨a, ra, sa, va, fa⟩ :=
    ExpertCount.execute ExpertCount.originalNames (model rest) bounds inputA outputA s
  obtain ⟨b, rb, sb, vb, fb⟩ :=
    ExpertCount.execute ExpertCount.candidateNames (model rest) bounds inputB outputB t
  rw [ExpertCount.original_expert_count_source, ExpertCount.candidate_expert_count_source]
  refine ⟨a, b, ⟨ra, sa⟩, ⟨rb, sb⟩, ?_, fa, fb⟩
  intro i inside
  change a.mem written17.original i = b.mem written17.candidate i
  have h := ExpertCount.total_congr ExpertCount.originalNames ExpertCount.candidateNames s t
    i 32 inside (Nat.le_refl _) same
  exact (va ⟨i, inside⟩).trans ((congrArg (Cell.mk (α := Word) .int) h).trans (vb ⟨i, inside⟩).symm)

def firstClamp : RegionPair := ⟨"vclamp_min", "candidate_vclamp_min", 1⟩
def secondClamp : RegionPair := ⟨"vclamp_min", "candidate_vclamp_min_1", 1⟩

def normalizationWrites : List RegionPair :=
  [firstClamp, secondClamp, ⟨"vsum_3", "candidate_vsum_3", 1⟩,
    ⟨"vfloor_divide", "candidate_vfloor_divide", 1⟩,
    ⟨"vsum_3", "candidate_vsum_4", 1⟩,
    ⟨"vfloor_divide", "candidate_vfloor_divide_1", 1⟩]

structure NormalizationFits (bounds : RegionName → Nat) : Prop where
  originalInput : 16 ≤ bounds "vsum_2"
  candidateInput : 16 ≤ bounds "candidate_vsum_2"
  originalCount : 1 ≤ bounds "vsum_3"
  originalHalf : 1 ≤ bounds "vfloor_divide"
  originalClamp : 1 ≤ bounds "vclamp_min"
  candidateCount : 1 ≤ bounds "candidate_vsum_3"
  candidateHalf : 1 ≤ bounds "candidate_vfloor_divide"
  candidateClamp : 1 ≤ bounds "candidate_vclamp_min"
  duplicateCount : 1 ≤ bounds "candidate_vsum_4"
  duplicateHalf : 1 ≤ bounds "candidate_vfloor_divide_1"
  duplicateClamp : 1 ≤ bounds "candidate_vclamp_min_1"

theorem normalization (rest : Algebra Word) (bounds : RegionName → Nat)
    (fit : NormalizationFits bounds) (s t : State Word) (same : written17.ReadsAgree s t) :
    ∃ a b, Trace (model rest) bounds ((StageSources.originalStages.drop 18).take 3).flatten s a ∧
      Trace (model rest) bounds (((StageSources.candidateStages.drop 18).take 3).flatten ++
        ((StageSources.candidateStages.drop 21).take 3).flatten) t b ∧
      firstClamp.ReadsAgree a b ∧ secondClamp.ReadsAgree a b ∧
      FrameOriginal normalizationWrites s a ∧ FrameCandidate normalizationWrites t b := by
  obtain ⟨a, ra, va, fa⟩ := Normalizer.originalPlan.execute (model rest) bounds
    fit.originalInput fit.originalCount fit.originalHalf fit.originalClamp s
  obtain ⟨b1, rb1, vb1, fb1⟩ := Normalizer.candidatePlan.execute (model rest) bounds
    fit.candidateInput fit.candidateCount fit.candidateHalf fit.candidateClamp t
  obtain ⟨b, rb, vb, fb⟩ := Normalizer.duplicatePlan.execute (model rest) bounds
    fit.candidateInput fit.duplicateCount fit.duplicateHalf fit.duplicateClamp b1
  have kept (r : RegionName) (i : Nat)
      (hc : r ≠ "candidate_vsum_3" ∨ 1 ≤ i) (hh : r ≠ "candidate_vfloor_divide" ∨ 1 ≤ i)
      (hn : r ≠ "candidate_vclamp_min" ∨ 1 ≤ i) : b1.mem r i = t.mem r i := fb1 r i hc hh hn
  have sameInput : ∀ i < 16, (s.mem "vsum_2" i).read .int = (b1.mem "candidate_vsum_2" i).read .int := by
    intro i hi
    have before := kept "candidate_vsum_2" i (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    rw [before]
    exact congrArg (fun x : Cell Word => x.read .int) (same i hi)
  have common := TokenCount.total_congr TokenCount.originalNames TokenCount.candidateNames s t
    (fun i hi => congrArg (fun x : Cell Word => x.read .int) (same i hi)) 16 (Nat.le_refl _)
  have duplicate := TokenCount.total_congr TokenCount.originalNames TokenCount.duplicateNames s b1
    sameInput 16 (Nat.le_refl _)
  rw [Normalizer.original_plan_source, Normalizer.candidate_plan_source, Normalizer.duplicate_plan_source]
  refine ⟨a, b, ra, rb1.concat rb, ?_, ?_, ?_, ?_⟩
  · intro i inside
    have hi : i = 0 := by change i < 1 at inside; omega
    subst i
    change a.mem "vclamp_min" 0 = b.mem "candidate_vclamp_min" 0
    have after : b.mem "candidate_vclamp_min" 0 = b1.mem "candidate_vclamp_min" 0 :=
      fb "candidate_vclamp_min" 0 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    rw [after]
    exact va.trans ((congrArg (fun x : Int => Cell.mk (α := Word) .int
      (Normalizer.word .clampAtOne (Normalizer.word .half x))) common).trans vb1.symm)
  · intro i inside
    have hi : i = 0 := by change i < 1 at inside; omega
    subst i
    exact va.trans ((congrArg (fun x : Int => Cell.mk (α := Word) .int
      (Normalizer.word .clampAtOne (Normalizer.word .half x))) duplicate).trans vb.symm)
  · intro r i outside
    exact fa r i (outside ⟨"vsum_3", "candidate_vsum_3", 1⟩ (by simp [normalizationWrites]))
      (outside ⟨"vfloor_divide", "candidate_vfloor_divide", 1⟩ (by simp [normalizationWrites]))
      (outside firstClamp (by simp [normalizationWrites]))
  · intro r i outside
    have early := kept r i
      (outside ⟨"vsum_3", "candidate_vsum_3", 1⟩ (by simp [normalizationWrites]))
      (outside ⟨"vfloor_divide", "candidate_vfloor_divide", 1⟩ (by simp [normalizationWrites]))
      (outside firstClamp (by simp [normalizationWrites]))
    exact (fb r i (outside ⟨"vsum_3", "candidate_vsum_4", 1⟩ (by simp [normalizationWrites]))
      (outside ⟨"vfloor_divide", "candidate_vfloor_divide_1", 1⟩ (by simp [normalizationWrites]))
      (outside secondClamp (by simp [normalizationWrites]))).trans early

#axiomsClean pairedStage17
#axiomsClean normalization

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix

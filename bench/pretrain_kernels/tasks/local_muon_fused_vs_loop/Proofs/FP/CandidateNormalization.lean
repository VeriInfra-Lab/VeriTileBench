import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateDivide

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateNormalization

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open VeriTile.Bench.PretrainKernels
open CandidatePrefix (captureWrite stepFrame carryRead)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

def columns (wide : Bool) : Nat := if wide then 264 else 136

def code (wide : Bool) : List ComputeStmt :=
  CandidatePrefix.code (columns wide) ++
    ((CandidateNorm.code wide 3 35904).surfaceBody ++
      ((CandidateClamp.code 3).surfaceBody ++ (CandidateDivide.code wide 107712).surfaceBody))

def writes : List Window :=
  CandidatePrefix.writes ++ [(("candidate_vlinalg_vector_norm" : RegionName),3),
    (("candidate_vclamp_min" : RegionName),3),(("candidate_vdiv" : RegionName),107712)]

theorem narrow_source : code Bool.false =
    (local_muon_fused_vs_loop.StageSources.candidateStages.take 12).flatten := by
  change CandidatePrefix.code 136 ++ ((CandidateNorm.code Bool.false 3 35904).surfaceBody ++
    ((CandidateClamp.code 3).surfaceBody ++ (CandidateDivide.code Bool.false 107712).surfaceBody)) = _
  simp only [CandidatePrefix.narrow_source, CandidateNorm.narrow_source,
    CandidateClamp.narrow_source, CandidateDivide.narrow_source]
  all_goals rfl

theorem wide_source : code Bool.true =
    (local_muon_fused_vs_loop_wide.StageSources.candidateStages.take 12).flatten := by
  change CandidatePrefix.code 264 ++ ((CandidateNorm.code Bool.true 3 35904).surfaceBody ++
    ((CandidateClamp.code 3).surfaceBody ++ (CandidateDivide.code Bool.true 107712).surfaceBody)) = _
  simp only [CandidatePrefix.wide_source, CandidateNorm.wide_source,
    CandidateClamp.wide_source, CandidateDivide.wide_source]
  all_goals rfl

attribute [local irreducible] CandidateNorm.execute CandidateClamp.execute CandidateDivide.execute in
theorem run_normalization (rest : Algebra Word) (b : RegionName → Nat) (wide : Bool) (s : State Word)
    (prefixFits : ∀ r ∈ CandidatePrefix.requiredPorts, 107712 ≤ b r)
    (normFits : 3 ≤ b "candidate_vlinalg_vector_norm")
    (clampFits : 3 ≤ b "candidate_vclamp_min")
    (outputFits : 107712 ≤ b "candidate_vdiv")
    (input : ∀ i < 107712, s.mem "input0" i = Cell.mk .bf16 (store16 gradient)) :
    ∃ t, Trace (model rest) b (code wide) s t ∧
      (∀ i < 107712, t.mem "candidate_vdiv" i = Cell.mk .bf16 (store16 candidateStart)) ∧
      Frames writes s t := by
  have layout : columns wide = 136 ∨ columns wide = 264 := by cases wide <;> decide
  obtain ⟨beforeNorm, prefixTrace, momentum, prefixFrame⟩ :=
    CandidatePrefix.run_prefix rest b (columns wide) layout s prefixFits input
  have momentumFits := prefixFits "candidate_vto_copy_3" (by decide)
  obtain ⟨beforeClamp, normStep, norms⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (CandidateNorm.execute rest wide 3 35904 beforeNorm)
    (CandidateNorm.safe rest wide 3 35904 beforeNorm b (Nat.le_refl 3) momentumFits normFits)
    (CandidateNorm.frame rest wide 3 35904 beforeNorm)
    (CandidateNorm.words rest wide 3 35904 beforeNorm (Nat.le_refl 3) momentum)
  obtain ⟨beforeDivide, clampStep, eps⟩ := captureWrite (Cell.mk .bf16 (store16 epsilon))
    (CandidateClamp.execute rest 3 beforeClamp)
    (CandidateClamp.safe rest 3 beforeClamp b normFits clampFits)
    (CandidateClamp.frame rest 3 beforeClamp)
    (CandidateClamp.words rest 3 beforeClamp norms)
  have normAndClampFrame := (stepFrame normStep).append (stepFrame clampStep)
  have momentumForDivide :=
    carryRead (r := "candidate_vto_copy_3") normAndClampFrame (by decide) momentum
  obtain ⟨t, divideStep, normalized⟩ := captureWrite (Cell.mk .bf16 (store16 candidateStart))
    (CandidateDivide.execute rest wide 107712 beforeDivide)
    (CandidateDivide.safe rest wide 107712 beforeDivide b momentumFits clampFits outputFits)
    (CandidateDivide.frame rest wide 107712 beforeDivide)
    (CandidateDivide.words rest wide 107712 beforeDivide momentumForDivide eps)
  refine ⟨t, prefixTrace.concat (normStep.trace.concat (clampStep.trace.concat divideStep.trace)),
    normalized, ?_⟩
  simpa only [writes, List.singleton_append] using prefixFrame.append
    ((stepFrame normStep).append ((stepFrame clampStep).append (stepFrame divideStep)))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean run_normalization

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateNormalization

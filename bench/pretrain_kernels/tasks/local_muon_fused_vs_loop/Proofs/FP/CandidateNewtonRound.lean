import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramUpdateLoop
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramSelect
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramAdd

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateNewtonRound

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (captureWrite stepFrame carryRead)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000

private def numbered (base : String) (index : Nat) : RegionName :=
  if index = 0 then base else base ++ "_" ++ toString index

def input (k : Fin 5) : RegionName :=
  if k.val = 0 then "candidate_vdiv" else numbered "candidate_vbaddbmm" (k.val - 1)

def output (k : Fin 5) : RegionName :=
  numbered "candidate_vbaddbmm" k.val

def region (k : Fin 5) (offset : Fin 10) : RegionName :=
  match offset.val with
  | 0 => numbered "candidate_vbmm" (2*k.val)
  | 1 => numbered "candidate_vmul" (3*k.val)
  | 2 => numbered "candidate_vle" (2*k.val)
  | 3 => numbered "candidate_vwhere" (2*k.val)
  | 4 => numbered "candidate_vbmm" (2*k.val+1)
  | 5 => numbered "candidate_vmul" (3*k.val+1)
  | 6 => numbered "candidate_vmul" (3*k.val+2)
  | 7 => numbered "candidate_vadd" k.val
  | 8 => numbered "candidate_vle" (2*k.val+1)
  | _ => numbered "candidate_vwhere" (2*k.val+1)

def stem (k : Fin 5) (offset : Nat) : String :=
  "r" ++ toString (12 + 11*k.val + offset)

def stages (k : Fin 5) : List (List ComputeStmt) := [
  (CandidateGram.code (stem k 0) (input k) (region k 0) Bool.false 136 136 264).surfaceBody,
  (CandidateGramScale.code (stem k 1) (region k 0) (region k 1) 55488 .unit).surfaceBody,
  (CandidateGramSelect.maskCode (stem k 2) (region k 2) 18496).surfaceBody,
  (CandidateGramSelect.selectCode (stem k 3) (region k 2) (region k 1) (region k 3) 55488).surfaceBody,
  (CandidateGram.code (stem k 4) (region k 3) (region k 4) Bool.true 136 136 136).surfaceBody,
  (CandidateGramScale.code (stem k 5) (region k 4) (region k 5) 55488 .square).surfaceBody,
  (CandidateGramScale.code (stem k 6) (region k 3) (region k 6) 55488 .linear).surfaceBody,
  (CandidateGramAdd.code (stem k 7) (region k 5) (region k 6) (region k 7) 55488).surfaceBody,
  (CandidateGramSelect.maskCode (stem k 8) (region k 8) 18496).surfaceBody,
  (CandidateGramSelect.selectCode (stem k 9) (region k 8) (region k 7) (region k 9) 55488).surfaceBody,
  (CandidateGramUpdate.code (stem k 10) (region k 9) (input k) (output k) 136 264 136).surfaceBody]

def writes (k : Fin 5) : List Window := [
  (region k 0,55488), (region k 1,55488), (region k 2,18496), (region k 3,55488),
  (region k 4,55488), (region k 5,55488), (region k 6,55488), (region k 7,55488),
  (region k 8,18496), (region k 9,55488), (output k,107712)]

theorem narrow_source (k : Fin 5) :
    stages k = (local_muon_fused_vs_loop.StageSources.candidateStages.drop (12+11*k.val)).take 11 := by
  fin_cases k <;> rfl

theorem wide_source (k : Fin 5) :
    stages k = (local_muon_fused_vs_loop_wide.StageSources.candidateStages.drop (12+11*k.val)).take 11 := by
  fin_cases k <;> rfl

private theorem unit_word : FP.mul .ieeeValue zero16 CandidateGramScale.Factor.unit.word = zero16 := by
  decide +kernel

private theorem square_product : FP.mul .ieeeValue (to32 zero16) (to32 zero16) = zero32 := by
  decide +kernel

private theorem polynomial_zero :
    FP.add .ieeeValue (FP.mul .ieeeValue zero16 CandidateGramScale.Factor.square.word)
      (FP.mul .ieeeValue zero16 CandidateGramScale.Factor.linear.word) = zero16 := by
  decide +kernel

theorem residual_product (k : Fin 5) :
    FP.mul .ieeeValue (to32 zero16) (to32 (repeatGrowth k.val candidateStart)) = zero32 := by
  revert k
  decide +kernel

attribute [local irreducible] CandidateGramScale.execute CandidateGramSelect.executeMask
  CandidateGramSelect.executeSelect CandidateGramAdd.execute in
theorem run_round (k : Fin 5) (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (fits : ∀ w ∈ (input k,107712) :: writes k, w.2 ≤ b w.1)
    (word : FP.Value .bf16)
    (inputWords : ∀ i < 107712, s.mem (input k) i = Cell.mk .bf16 (store16 word))
    (gramZero : FP.mul .ieeeValue (to32 word) (to32 word) = zero32)
    (residualZero : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    ∃ t, Trace (model rest) b (stages k).flatten s t ∧
      (∀ i < 107712, t.mem (output k) i = Cell.mk .bf16 (store16 (grow word))) ∧
      Frames (writes k) s t := by
  have boundInput : 107712 ≤ b (input k) := fits (input k,107712) (by simp)
  have bound0 : 55488 ≤ b (region k 0) := fits (region k 0,55488) (by simp [writes])
  have bound1 : 55488 ≤ b (region k 1) := fits (region k 1,55488) (by simp [writes])
  have bound2 : 18496 ≤ b (region k 2) := fits (region k 2,18496) (by simp [writes])
  have bound3 : 55488 ≤ b (region k 3) := fits (region k 3,55488) (by simp [writes])
  have bound4 : 55488 ≤ b (region k 4) := fits (region k 4,55488) (by simp [writes])
  have bound5 : 55488 ≤ b (region k 5) := fits (region k 5,55488) (by simp [writes])
  have bound6 : 55488 ≤ b (region k 6) := fits (region k 6,55488) (by simp [writes])
  have bound7 : 55488 ≤ b (region k 7) := fits (region k 7,55488) (by simp [writes])
  have bound8 : 18496 ≤ b (region k 8) := fits (region k 8,18496) (by simp [writes])
  have bound9 : 55488 ≤ b (region k 9) := fits (region k 9,55488) (by simp [writes])
  have bound10 : 107712 ≤ b (output k) := fits (output k,107712) (by simp [writes])

  obtain ⟨g, gTrace, gramWords, gFrame⟩ := CandidateGram.run_matrix rest b (stem k 0)
    (input k) (region k 0) Bool.false (by fin_cases k <;> decide) boundInput bound0 s word inputWords gramZero
  obtain ⟨u, uStep, unitWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (CandidateGramScale.execute rest (stem k 1) (region k 0) (region k 1) 55488 .unit g)
    (CandidateGramScale.safe rest (stem k 1) (region k 0) (region k 1) 55488 .unit g b bound0 bound1)
    (CandidateGramScale.frame rest (stem k 1) (region k 0) (region k 1) 55488 .unit g)
    (by simpa only [unit_word] using
      (CandidateGramScale.words rest (stem k 1) (region k 0) (region k 1)
        55488 .unit g zero16 gramWords))
  let mExec := CandidateGramSelect.executeMask rest (stem k 2) (region k 2) 18496 u
  let m := mExec.val
  have mTrace : Trace (model rest) b (CandidateGramSelect.maskCode (stem k 2) (region k 2) 18496).surfaceBody u m :=
    ⟨mExec.property, CandidateGramSelect.safeMask rest (stem k 2) (region k 2) 18496 u b bound2⟩
  have mFrame : Frames [(region k 2,18496)] u m := by
    intro q i outside
    exact CandidateGramSelect.frameMask rest (stem k 2) (region k 2) 18496 u q i (outside (region k 2,18496) (by simp))
  have unitRead := carryRead mFrame (r := region k 1) (by fin_cases k <;> decide) unitWords
  obtain ⟨sel, selStep, selWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (CandidateGramSelect.executeSelect rest (stem k 3) (region k 2) (region k 1) (region k 3) 55488 m)
    (CandidateGramSelect.safeSelect rest (stem k 3) (region k 2) (region k 1) (region k 3) 55488 m b bound2 bound1 bound3)
    (CandidateGramSelect.frameSelect rest (stem k 3) (region k 2) (region k 1) (region k 3) 55488 m)
    (CandidateGramSelect.select_words rest (stem k 3) (region k 2) (region k 1) (region k 3) 55488 m zero16 unitRead)
  obtain ⟨sq, sqTrace, sqWords, sqFrame⟩ := CandidateGram.run_matrix rest b (stem k 4)
    (region k 3) (region k 4) Bool.true (by fin_cases k <;> decide) bound3 bound4 sel zero16 selWords square_product
  let a := FP.mul .ieeeValue zero16 CandidateGramScale.Factor.square.word
  let c := FP.mul .ieeeValue zero16 CandidateGramScale.Factor.linear.word
  obtain ⟨aState, aStep, aWords⟩ := captureWrite (Cell.mk .bf16 (store16 a))
    (CandidateGramScale.execute rest (stem k 5) (region k 4) (region k 5) 55488 .square sq)
    (CandidateGramScale.safe rest (stem k 5) (region k 4) (region k 5) 55488 .square sq b bound4 bound5)
    (CandidateGramScale.frame rest (stem k 5) (region k 4) (region k 5) 55488 .square sq)
    (CandidateGramScale.words rest (stem k 5) (region k 4) (region k 5) 55488 .square sq zero16 sqWords)
  have selected := carryRead (sqFrame.append (stepFrame aStep)) (r := region k 3)
    (by fin_cases k <;> decide) selWords
  obtain ⟨cState, cStep, cWords⟩ := captureWrite (Cell.mk .bf16 (store16 c))
    (CandidateGramScale.execute rest (stem k 6) (region k 3) (region k 6) 55488 .linear aState)
    (CandidateGramScale.safe rest (stem k 6) (region k 3) (region k 6) 55488 .linear aState b bound3 bound6)
    (CandidateGramScale.frame rest (stem k 6) (region k 3) (region k 6) 55488 .linear aState)
    (CandidateGramScale.words rest (stem k 6) (region k 3) (region k 6) 55488 .linear aState zero16 selected)
  have aRead := carryRead (stepFrame cStep) (r := region k 5) (by fin_cases k <;> decide) aWords
  obtain ⟨added, addedStep, addedWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (CandidateGramAdd.execute rest (stem k 7) (region k 5) (region k 6) (region k 7) 55488 cState)
    (CandidateGramAdd.safe rest (stem k 7) (region k 5) (region k 6) (region k 7) 55488 cState b bound5 bound6 bound7)
    (CandidateGramAdd.frame rest (stem k 7) (region k 5) (region k 6) (region k 7) 55488 cState)
    (by simpa only [a, c, polynomial_zero] using
      (CandidateGramAdd.words rest (stem k 7) (region k 5) (region k 6)
        (region k 7) 55488 cState a c aRead cWords))
  let maskExec := CandidateGramSelect.executeMask rest (stem k 8) (region k 8) 18496 added
  let masked := maskExec.val
  have maskTrace : Trace (model rest) b (CandidateGramSelect.maskCode (stem k 8) (region k 8) 18496).surfaceBody added masked :=
    ⟨maskExec.property, CandidateGramSelect.safeMask rest (stem k 8) (region k 8) 18496 added b bound8⟩
  have maskFrame : Frames [(region k 8,18496)] added masked := by
    intro q i outside
    exact CandidateGramSelect.frameMask rest (stem k 8) (region k 8) 18496 added q i (outside (region k 8,18496) (by simp))
  have addRead := carryRead maskFrame (r := region k 7) (by fin_cases k <;> decide) addedWords
  obtain ⟨last, lastStep, lastWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (CandidateGramSelect.executeSelect rest (stem k 9) (region k 8) (region k 7) (region k 9) 55488 masked)
    (CandidateGramSelect.safeSelect rest (stem k 9) (region k 8) (region k 7) (region k 9) 55488 masked b bound8 bound7 bound9)
    (CandidateGramSelect.frameSelect rest (stem k 9) (region k 8) (region k 7) (region k 9) 55488 masked)
    (CandidateGramSelect.select_words rest (stem k 9) (region k 8) (region k 7) (region k 9) 55488 masked zero16 addRead)
  have prefixFrame := gFrame.append (
    (stepFrame uStep).append (
    mFrame.append (
    (stepFrame selStep).append (
    sqFrame.append (
    (stepFrame aStep).append (
    (stepFrame cStep).append (
    (stepFrame addedStep).append (
    maskFrame.append ((stepFrame lastStep))))))))))

  have inputRetained := carryRead prefixFrame (r := input k) (by fin_cases k <;> decide) inputWords
  obtain ⟨t, tailTrace, tailWords, tailFrame⟩ := CandidateGramUpdate.run_matrix rest b (stem k 10)
    (region k 9) (input k) (output k) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    bound9 boundInput bound10 last word lastWords inputRetained residualZero
  refine ⟨t, ?_, tailWords, ?_⟩
  · simpa only [stages, List.flatten_cons, List.flatten_nil, List.append_nil] using
    gTrace.concat (
    uStep.trace.concat (
    mTrace.concat (
    selStep.trace.concat (
    sqTrace.concat (
    aStep.trace.concat (
    cStep.trace.concat (
    addedStep.trace.concat (
    maskTrace.concat (
    lastStep.trace.concat (tailTrace))))))))))
  · exact prefixFrame.append tailFrame

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean residual_product
#axiomsClean run_round

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateNewtonRound

import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalPolynomial
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalLerp
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalScatter
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalDivide

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalGroupPrefix

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (captureWrite carryRead stepFrame)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 17500000

def previous (g : Fin 3) : RegionName :=
  if g.val = 2 then "vselect_scatter_3" else "vselect_scatter"

def momentumOut (g : Fin 3) : RegionName :=
  if g.val = 0 then "vselect_scatter"
  else if g.val = 1 then "vselect_scatter_3" else "vselect_scatter_6"

def firstOut (g : Fin 3) : RegionName :=
  if g.val = 0 then "vlerp" else "vlerp_" ++ toString (2*g.val)

def secondOut (g : Fin 3) : RegionName := "vlerp_" ++ toString (2*g.val+1)

def normOut (g : Fin 3) : RegionName :=
  if g.val = 0 then "vlinalg_vector_norm" else "vlinalg_vector_norm_" ++ toString g.val

def clampOut (g : Fin 3) : RegionName :=
  if g.val = 0 then "vclamp" else "vclamp_" ++ toString g.val

def stem (g : Fin 3) (offset : Nat) : String := "r" ++ toString (25*g.val+offset)

def firstCode (g : Fin 3) (cols : Nat) : ComputeKernel :=
  if g.val = 0 then OriginalFirstMomentum.code 35904 cols
  else OriginalLerp.code (stem g 0) (previous g) "input0" (firstOut g)
    35904 cols g.val .firstShifted

def scatterCode (g : Fin 3) (cols : Nat) : ComputeKernel :=
  if g.val = 0 then OriginalScatter.first (firstOut g) (momentumOut g) 107712 cols
  else OriginalScatter.code (stem g 1) (firstOut g) (previous g)
    (momentumOut g) g.val 107712 cols

def secondKind (g : Fin 3) : OriginalLerp.Kind :=
  if g.val = 0 then .secondBase else .secondShifted

def stages (g : Fin 3) (wide : Bool) : List (List ComputeStmt) :=
  let cols := CandidateNormalization.columns wide
  [(firstCode g cols).surfaceBody, (scatterCode g cols).surfaceBody,
    (OriginalLerp.code (stem g 2) "input0" (momentumOut g) (secondOut g) 35904 cols g.val (secondKind g)).surfaceBody,
    (OriginalNorm.code wide (stem g 3) (secondOut g) (normOut g) 35904).surfaceBody,
    (OriginalClamp.code (stem g 4) (normOut g) (clampOut g) 1).surfaceBody,
    (OriginalDivide.code wide (stem g 5) (secondOut g) (clampOut g) (OriginalPolynomial.normalized g) 35904).surfaceBody]

def writes (g : Fin 3) : List Window := [
  (firstOut g,35904), (momentumOut g,107712), (secondOut g,35904),
  (normOut g,1), (clampOut g,1), (OriginalPolynomial.normalized g,35904)]

def requiredPorts (g : Fin 3) : List Window :=
  ("input0",107712) :: (if g.val = 0 then writes g else (previous g,107712) :: writes g)

theorem narrow_source (g : Fin 3) :
    stages g Bool.false = (local_muon_fused_vs_loop.StageSources.originalStages.drop (25*g.val)).take 6 := by
  fin_cases g <;> rfl

theorem wide_source (g : Fin 3) :
    stages g Bool.true = (local_muon_fused_vs_loop_wide.StageSources.originalStages.drop (25*g.val)).take 6 := by
  fin_cases g <;> rfl

attribute [local irreducible] OriginalFirstMomentum.execute OriginalLerp.execute in
private theorem run_first (g : Fin 3) (rest : Algebra Word) (b : RegionName → Nat)
    (cols : Nat) (layout : cols = 136 ∨ cols = 264) (s : State Word)
    (inFit : 107712 ≤ b "input0") (prevFit : g.val ≠ 0 → 107712 ≤ b (previous g))
    (outFit : 35904 ≤ b (firstOut g))
    (gradientWords : ∀ i, s.mem "input0" i = Cell.mk .bf16 (store16 gradient))
    (prevWords : g.val ≠ 0 → ∀ i < 107712, s.mem (previous g) i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (firstCode g cols).surfaceBody s t ∧
      (∀ i < 35904, t.mem (firstOut g) i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames [(firstOut g,35904)] s t := by
  by_cases noPrev : g.val = 0
  · have region : firstOut g = "vlerp" := by simp [firstOut,noPrev]
    rw [region, firstCode, if_pos noPrev]
    obtain ⟨t, step, words⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
      (OriginalFirstMomentum.execute rest 35904 cols s)
      (OriginalFirstMomentum.safe rest 35904 cols layout s b (by omega) (by simpa [region] using outFit))
      (OriginalFirstMomentum.frame rest 35904 cols s)
      (OriginalFirstMomentum.words rest 35904 cols s gradientWords)
    exact ⟨t, step.trace, words, stepFrame step⟩
  · rw [firstCode, if_neg noPrev]
    obtain ⟨t, step, words⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
      (OriginalLerp.execute rest (stem g 0) (previous g) "input0" (firstOut g) 35904 cols g.val .firstShifted s)
      (OriginalLerp.safe rest (stem g 0) (previous g) "input0" (firstOut g) 35904 cols g.val
        .firstShifted layout g.isLt s b (prevFit noPrev) inFit outFit)
      (OriginalLerp.frame rest (stem g 0) (previous g) "input0" (firstOut g) 35904 cols g.val .firstShifted s)
      (by simpa only [OriginalLerp.first_zero] using
        (OriginalLerp.words rest (stem g 0) (previous g) "input0" (firstOut g) 35904 cols g.val
          .firstShifted layout g.isLt s zero16 gradient (prevWords noPrev) (fun i _ => gradientWords i)))
    exact ⟨t, step.trace, words, stepFrame step⟩

attribute [local irreducible] OriginalScatter.execute OriginalLerp.execute OriginalNorm.execute
  OriginalClamp.execute OriginalDivide.execute in
theorem run_prefix (g : Fin 3) (wide : Bool) (rest : Algebra Word) (b : RegionName → Nat)
    (s : State Word) (fits : ∀ w ∈ requiredPorts g, w.2 ≤ b w.1)
    (gradientWords : ∀ i, s.mem "input0" i = Cell.mk .bf16 (store16 gradient))
    (prevWords : g.val ≠ 0 → ∀ i < 107712, s.mem (previous g) i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (stages g wide).flatten s t ∧
      (∀ i < 35904, t.mem (OriginalPolynomial.normalized g) i = Cell.mk .bf16 (store16 zero16)) ∧
      (∀ i < 107712, t.mem (momentumOut g) i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames (writes g) s t := by
  let cols := CandidateNormalization.columns wide
  have layout : cols = 136 ∨ cols = 264 := by cases wide <;> decide
  have inFit : 107712 ≤ b "input0" := fits ("input0",107712) (by simp [requiredPorts])
  have prevFit (h : g.val ≠ 0) : 107712 ≤ b (previous g) :=
    fits (previous g,107712) (by simp [requiredPorts,h])
  have writeFit (w : Window) (h : w ∈ writes g) : w.2 ≤ b w.1 := by
    apply fits w
    by_cases h0 : g.val = 0 <;> simp [requiredPorts,h0,h]
  have firstFit : 35904 ≤ b (firstOut g) := writeFit (firstOut g,35904) (by simp [writes])
  have scatterFit : 107712 ≤ b (momentumOut g) := writeFit (momentumOut g,107712) (by simp [writes])
  have secondFit : 35904 ≤ b (secondOut g) := writeFit (secondOut g,35904) (by simp [writes])
  have normFit : 1 ≤ b (normOut g) := writeFit (normOut g,1) (by simp [writes])
  have clampFit : 1 ≤ b (clampOut g) := writeFit (clampOut g,1) (by simp [writes])
  have divFit : 35904 ≤ b (OriginalPolynomial.normalized g) :=
    writeFit (OriginalPolynomial.normalized g,35904) (by simp [writes])
  obtain ⟨first, firstTrace, firstWords, firstFrame⟩ :=
    run_first g rest b cols layout s inFit prevFit firstFit gradientWords prevWords
  let init : Bool := decide (g.val = 0)
  have hasPrevious (h : init = Bool.false) : g.val ≠ 0 := by
    intro zero
    simp [init,zero] at h
  have incoming (h : init = Bool.false) :
      ∀ i < 107712, first.mem (previous g) i = Cell.mk .bf16 (store16 zero16) :=
    carryRead firstFrame (by fin_cases g <;> decide) (prevWords (hasPrevious h))
  obtain ⟨scattered, sStep, scatteredWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalScatter.execute rest init (stem g 1) (firstOut g) (previous g) (momentumOut g)
      g.val 107712 cols first)
    (OriginalScatter.safe rest init (stem g 1) (firstOut g) (previous g) (momentumOut g)
      g.val 107712 cols layout first b firstFit (fun h => prevFit (hasPrevious h)) scatterFit)
    (OriginalScatter.frame rest init (stem g 1) (firstOut g) (previous g) (momentumOut g)
      g.val 107712 cols first)
    (OriginalScatter.words rest init (stem g 1) (firstOut g) (previous g) (momentumOut g)
      g.val 107712 cols layout first firstWords incoming)
  have scatterTrace : Trace (model rest) b (scatterCode g cols).surfaceBody first scattered := by
    simpa only [OriginalScatter.program,scatterCode,init,decide_eq_true_eq] using sStep.trace
  have gradientRead := carryRead (firstFrame.append (stepFrame sStep)) (r := "input0") (n := 107712)
    (by fin_cases g <;> decide) (fun i _ => gradientWords i)
  have secondZero : OriginalLerp.lerp (secondKind g) gradient zero16 = zero16 := by
    simpa only [secondKind,init,decide_eq_true_eq] using OriginalLerp.second_zero init
  obtain ⟨second, secondStep, secondWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalLerp.execute rest (stem g 2) "input0" (momentumOut g) (secondOut g)
      35904 cols g.val (secondKind g) scattered)
    (OriginalLerp.safe rest (stem g 2) "input0" (momentumOut g) (secondOut g) 35904 cols g.val
      (secondKind g) layout g.isLt scattered b inFit scatterFit secondFit)
    (OriginalLerp.frame rest (stem g 2) "input0" (momentumOut g) (secondOut g)
      35904 cols g.val (secondKind g) scattered)
    (by simpa only [secondZero] using
      (OriginalLerp.words rest (stem g 2) "input0" (momentumOut g) (secondOut g) 35904 cols g.val
        (secondKind g) layout g.isLt scattered gradient zero16 gradientRead scatteredWords))
  obtain ⟨norm, normStep, normWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalNorm.execute rest wide (stem g 3) (secondOut g) (normOut g) 35904 second)
    (OriginalNorm.safe rest wide (stem g 3) (secondOut g) (normOut g) 35904 second b secondFit normFit)
    (OriginalNorm.frame rest wide (stem g 3) (secondOut g) (normOut g) 35904 second)
    (OriginalNorm.words rest wide (stem g 3) (secondOut g) (normOut g) 35904 second secondWords)
  obtain ⟨clamp, clampStep, clampWords⟩ := captureWrite (Cell.mk .bf16 (store16 epsilon))
    (OriginalClamp.execute rest (stem g 4) (normOut g) (clampOut g) 1 norm)
    (OriginalClamp.safe rest (stem g 4) (normOut g) (clampOut g) 1 norm b normFit clampFit)
    (OriginalClamp.frame rest (stem g 4) (normOut g) (clampOut g) 1 norm)
    (OriginalClamp.words rest (stem g 4) (normOut g) (clampOut g) 1 norm (normWords 0 (by decide)))
  have momentumRead := carryRead ((stepFrame normStep).append (stepFrame clampStep)) (r := secondOut g)
    (by fin_cases g <;> decide) secondWords
  obtain ⟨t, divStep, divWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalDivide.execute rest wide (stem g 5) (secondOut g) (clampOut g)
      (OriginalPolynomial.normalized g) 35904 clamp)
    (OriginalDivide.safe rest wide (stem g 5) (secondOut g) (clampOut g)
      (OriginalPolynomial.normalized g) 35904 clamp b secondFit clampFit divFit)
    (OriginalDivide.frame rest wide (stem g 5) (secondOut g) (clampOut g)
      (OriginalPolynomial.normalized g) 35904 clamp)
    (OriginalDivide.words rest wide (stem g 5) (secondOut g) (clampOut g)
      (OriginalPolynomial.normalized g) 35904 clamp momentumRead (clampWords 0 (by decide)))
  have afterScatter := (stepFrame secondStep).append
    ((stepFrame normStep).append ((stepFrame clampStep).append (stepFrame divStep)))
  refine ⟨t, ?_, divWords, carryRead afterScatter (by fin_cases g <;> decide) scatteredWords,
    firstFrame.append ((stepFrame sStep).append afterScatter)⟩
  simpa only [stages,List.flatten_cons,List.flatten_nil,List.append_nil] using
    firstTrace.concat (scatterTrace.concat (secondStep.trace.concat (normStep.trace.concat
      (clampStep.trace.concat divStep.trace))))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean run_prefix

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalGroupPrefix

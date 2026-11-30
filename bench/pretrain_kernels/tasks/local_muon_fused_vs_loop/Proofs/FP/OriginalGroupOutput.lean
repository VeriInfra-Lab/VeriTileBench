import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalGroupPrefix
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalDecay
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalWeightAdd

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalGroupOutput

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (captureWrite carryRead stepFrame)
open OriginalGroupPrefix (stem)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 18000000

def input (g : Fin 3) : RegionName :=
  if g.val = 0 then "parameter0" else if g.val = 1 then "vselect_scatter_2" else "vselect_scatter_5"

def next (g : Fin 3) : RegionName :=
  "vselect_scatter_" ++ toString (3*g.val+2)

def decayed (g : Fin 3) : RegionName :=
  if g.val = 0 then "vmul" else "vmul_" ++ toString g.val

def scattered (g : Fin 3) : RegionName :=
  "vselect_scatter_" ++ toString (3*g.val+1)

def added (g : Fin 3) : RegionName :=
  if g.val = 0 then "vadd" else "vadd_" ++ toString g.val

def writes (g : Fin 3) : List Window :=
  [(decayed g,35904), (scattered g,107712), (added g,35904), (next g,107712)]

def requiredPorts (g : Fin 3) : List Window :=
  (input g,107712) :: (OriginalPolynomial.output g 4,35904) :: writes g

def stages (g : Fin 3) (wide : Bool) : List (List ComputeStmt) :=
  let cols := CandidateNormalization.columns wide
  let first : Bool := decide (g.val = 0)
  let offset := g.val * 35904
  [(OriginalDecay.code (stem g 21) (input g) (decayed g) 35904 offset wide first).surfaceBody,
    (OriginalScatter.code (stem g 22) (decayed g) (input g) (scattered g) g.val 107712 cols).surfaceBody,
    (OriginalWeightAdd.code (stem g 23) (scattered g) (OriginalPolynomial.output g 4) (added g)
      35904 offset wide first).surfaceBody,
    (OriginalScatter.code (stem g 24) (added g) (scattered g) (next g) g.val 107712 cols).surfaceBody]

theorem narrow_source (g : Fin 3) :
    stages g Bool.false = (local_muon_fused_vs_loop.StageSources.originalStages.drop (25*g.val+21)).take 4 := by
  fin_cases g <;> rfl

theorem wide_source (g : Fin 3) :
    stages g Bool.true = (local_muon_fused_vs_loop_wide.StageSources.originalStages.drop (25*g.val+21)).take 4 := by
  fin_cases g <;> rfl

attribute [local irreducible] OriginalDecay.execute OriginalScatter.execute OriginalWeightAdd.execute in
theorem run_output (g : Fin 3) (wide : Bool) (rest : Algebra Word) (b : RegionName → Nat)
    (s : State Word) (fits : ∀ w ∈ requiredPorts g, w.2 ≤ b w.1)
    (parameters : ∀ i < 107712, s.mem (input g) i = Cell.mk .bf16 (store16 zero16))
    (directions : ∀ i < 35904, s.mem (OriginalPolynomial.output g 4) i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (stages g wide).flatten s t ∧
      (∀ i < 107712, t.mem (next g) i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames (writes g) s t := by
  let cols := CandidateNormalization.columns wide
  let first : Bool := decide (g.val = 0)
  let offset := g.val * 35904
  have layout : cols = 136 ∨ cols = 264 := by cases wide <;> decide
  have offsetFit : offset ≤ 71808 := by have hg := g.isLt; unfold offset; omega
  have hInput : 107712 ≤ b (input g) := fits (input g,107712) (by simp [requiredPorts])
  have hDirections : 35904 ≤ b (OriginalPolynomial.output g 4) :=
    fits (OriginalPolynomial.output g 4,35904) (by simp [requiredPorts])
  have hDecayed : 35904 ≤ b (decayed g) := fits (decayed g,35904) (by simp [requiredPorts,writes])
  have hScattered : 107712 ≤ b (scattered g) := fits (scattered g,107712) (by simp [requiredPorts,writes])
  have hAdded : 35904 ≤ b (added g) := fits (added g,35904) (by simp [requiredPorts,writes])
  have hNext : 107712 ≤ b (next g) := fits (next g,107712) (by simp [requiredPorts,writes])
  obtain ⟨dec, dStep, dWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalDecay.execute rest (stem g 21) (input g) (decayed g) 35904 offset wide first s)
    (OriginalDecay.safe rest (stem g 21) (input g) (decayed g) 35904 offset wide first offsetFit s b hInput hDecayed)
    (OriginalDecay.frame rest (stem g 21) (input g) (decayed g) 35904 offset wide first s)
    (OriginalDecay.words rest (stem g 21) (input g) (decayed g) 35904 offset wide first offsetFit s parameters)
  have retained := carryRead (stepFrame dStep) (r := input g) (by fin_cases g <;> decide) parameters
  obtain ⟨sc, sStep, sWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalScatter.execute rest Bool.false (stem g 22) (decayed g) (input g) (scattered g) g.val 107712 cols dec)
    (OriginalScatter.safe rest Bool.false (stem g 22) (decayed g) (input g) (scattered g)
      g.val 107712 cols layout dec b hDecayed (fun _ => hInput) hScattered)
    (OriginalScatter.frame rest Bool.false (stem g 22) (decayed g) (input g) (scattered g) g.val 107712 cols dec)
    (OriginalScatter.words rest Bool.false (stem g 22) (decayed g) (input g) (scattered g)
      g.val 107712 cols layout dec dWords (fun _ => retained))
  have directionRead := carryRead ((stepFrame dStep).append (stepFrame sStep))
    (r := OriginalPolynomial.output g 4) (by fin_cases g <;> decide) directions
  obtain ⟨add, aStep, aWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalWeightAdd.execute rest (stem g 23) (scattered g) (OriginalPolynomial.output g 4) (added g)
      35904 offset wide first sc)
    (OriginalWeightAdd.safe rest (stem g 23) (scattered g) (OriginalPolynomial.output g 4) (added g)
      35904 offset wide first offsetFit sc b hScattered hDirections hAdded)
    (OriginalWeightAdd.frame rest (stem g 23) (scattered g) (OriginalPolynomial.output g 4) (added g)
      35904 offset wide first sc)
    (OriginalWeightAdd.words rest (stem g 23) (scattered g) (OriginalPolynomial.output g 4) (added g)
      35904 offset wide first offsetFit sc sWords directionRead)
  have previousRead := carryRead (stepFrame aStep) (r := scattered g) (by fin_cases g <;> decide) sWords
  obtain ⟨t, nStep, nWords⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalScatter.execute rest Bool.false (stem g 24) (added g) (scattered g) (next g) g.val 107712 cols add)
    (OriginalScatter.safe rest Bool.false (stem g 24) (added g) (scattered g) (next g) g.val 107712 cols
      layout add b hAdded (fun _ => hScattered) hNext)
    (OriginalScatter.frame rest Bool.false (stem g 24) (added g) (scattered g) (next g) g.val 107712 cols add)
    (OriginalScatter.words rest Bool.false (stem g 24) (added g) (scattered g) (next g) g.val 107712 cols
      layout add aWords (fun _ => previousRead))
  refine ⟨t, ?_, nWords, (stepFrame dStep).append
    ((stepFrame sStep).append ((stepFrame aStep).append (stepFrame nStep)))⟩
  simpa only [stages,List.flatten_cons,List.flatten_nil,List.append_nil] using
    dStep.trace.concat (sStep.trace.concat (aStep.trace.concat nStep.trace))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean run_output

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalGroupOutput

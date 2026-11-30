import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalGroupOutput
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalPublish

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalWhole

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (captureWrite carryRead)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000

def groupPorts (g : Fin 3) : List Window :=
  OriginalGroupPrefix.requiredPorts g ++ OriginalPolynomial.requiredPorts g ++
    OriginalGroupOutput.requiredPorts g

def requiredPorts : List Window :=
  (([0,1,2] : List (Fin 3)).flatMap groupPorts) ++
    ([("vselect_scatter_8",107712), ("out",107712)] : List Window)

def groupCode (g : Fin 3) (wide : Bool) : List ComputeStmt :=
  (OriginalGroupPrefix.stages g wide).flatten ++
    (OriginalPolynomial.code g ++ (OriginalGroupOutput.stages g wide).flatten)

def groupWindows (g : Fin 3) : List Window :=
  OriginalGroupPrefix.writes g ++ (OriginalPolynomial.windows g ++ OriginalGroupOutput.writes g)

def code (wide : Bool) : List ComputeStmt :=
  groupCode 0 wide ++ (groupCode 1 wide ++ (groupCode 2 wide ++
    (OriginalPublish.code 107712 (CandidateNormalization.columns wide)).surfaceBody))

theorem narrow_group (g : Fin 3) :
    groupCode g Bool.false =
      ((local_muon_fused_vs_loop.StageSources.originalStages.drop (25*g.val)).take 25).flatten := by
  simp only [groupCode,OriginalGroupPrefix.narrow_source,OriginalPolynomial.narrow_phase,
    OriginalGroupOutput.narrow_source]
  fin_cases g <;> rfl

theorem wide_group (g : Fin 3) :
    groupCode g Bool.true =
      ((local_muon_fused_vs_loop_wide.StageSources.originalStages.drop (25*g.val)).take 25).flatten := by
  simp only [groupCode,OriginalGroupPrefix.wide_source,OriginalPolynomial.wide_phase,
    OriginalGroupOutput.wide_source]
  fin_cases g <;> rfl

theorem narrow_source : code Bool.false = local_muon_fused_vs_loop.Kernels.original.surfaceBody := by
  rw [← local_muon_fused_vs_loop.StageSources.original_source]
  simp only [code,narrow_group,CandidateNormalization.columns,Bool.false_eq_true,if_false,
    OriginalPublish.narrow_source]
  rfl

theorem wide_source : code Bool.true = local_muon_fused_vs_loop_wide.Kernels.original.surfaceBody := by
  rw [← local_muon_fused_vs_loop_wide.StageSources.original_source]
  simp only [code,wide_group,CandidateNormalization.columns,if_true,OriginalPublish.wide_source]
  rfl

private theorem keep_input {s t : State Word} {windows : List Window}
    (frame : Frames windows s t) (fresh : ("input0" : RegionName) ∉ windows.map Prod.fst)
    (source : ∀ i, s.mem "input0" i = Cell.mk .bf16 (store16 gradient)) :
    ∀ i, t.mem "input0" i = Cell.mk .bf16 (store16 gradient) := by
  intro i
  exact (carryRead frame fresh (n := i+1) (fun j _ => source j)) i (Nat.lt_succ_self i)

theorem run_group (rest : Algebra Word) (b : RegionName → Nat) (g : Fin 3) (wide : Bool)
    (s : State Word)
    (fits : ∀ w ∈ groupPorts g, w.2 ≤ b w.1)
    (gradientWords : ∀ i, s.mem "input0" i = Cell.mk .bf16 (store16 gradient))
    (previousMom : g.val ≠ 0 → ∀ i < 107712,
      s.mem (OriginalGroupPrefix.previous g) i = Cell.mk .bf16 (store16 zero16))
    (parameters : ∀ i < 107712, s.mem (OriginalGroupOutput.input g) i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (groupCode g wide) s t ∧
      (∀ i < 107712, t.mem (OriginalGroupOutput.next g) i = Cell.mk .bf16 (store16 zero16)) ∧
      (∀ i < 107712, t.mem (OriginalGroupPrefix.momentumOut g) i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames (groupWindows g) s t := by
  obtain ⟨norm, prefixTrace, normalized, momentum, prefixFrame⟩ :=
    OriginalGroupPrefix.run_prefix g wide rest b s
      (fun w h => fits w (by simp only [groupPorts,List.mem_append]; exact Or.inl (Or.inl h)))
      gradientWords previousMom
  obtain ⟨polynomial, matrixTrace, direction, matrixFrame⟩ :=
    OriginalPolynomial.run_phase rest b g norm
      (fun w h => fits w (by simp only [groupPorts,List.mem_append]; exact Or.inl (Or.inr h))) normalized
  have preserved := carryRead (prefixFrame.append matrixFrame) (r := OriginalGroupOutput.input g)
    (by fin_cases g <;> decide) parameters
  obtain ⟨t, outTrace, output, outFrame⟩ := OriginalGroupOutput.run_output g wide rest b polynomial
    (fun w h => fits w (by simp only [groupPorts,List.mem_append]; exact Or.inr h)) preserved direction
  refine ⟨t, prefixTrace.concat (matrixTrace.concat outTrace), output, ?_,
    prefixFrame.append (matrixFrame.append outFrame)⟩
  exact carryRead (matrixFrame.append outFrame) (by fin_cases g <;> decide) momentum

attribute [local irreducible] OriginalPublish.execute in
theorem run_original (rest : Algebra Word) (b : RegionName → Nat) (wide : Bool) (s : State Word)
    (fits : ∀ w ∈ requiredPorts, w.2 ≤ b w.1)
    (gradientWords : ∀ i, s.mem "input0" i = Cell.mk .bf16 (store16 gradient))
    (parameters : ∀ i < 107712, s.mem "parameter0" i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (code wide) s t ∧
      ∀ i < 107712, t.mem "out" i = Cell.mk .bf16 (store16 zero16) := by
  have groupFits (g : Fin 3) (w : Window) (inside : w ∈ groupPorts g) : w.2 ≤ b w.1 :=
    fits w (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,(by fin_cases g <;> decide),inside⟩))
  obtain ⟨g0, t0, p0, m0, f0⟩ := run_group rest b 0 wide s (groupFits 0)
    gradientWords (fun h => (h rfl).elim) parameters
  have firstGrad := keep_input f0 (by decide) gradientWords
  obtain ⟨g1, t1, p1, m1, f1⟩ := run_group rest b 1 wide g0 (groupFits 1)
    firstGrad (fun _ => m0) p0
  have nextGrad := keep_input f1 (by decide) firstGrad
  obtain ⟨g2, t2, p2, _, _⟩ := run_group rest b 2 wide g1 (groupFits 2)
    nextGrad (fun _ => m1) p1
  let cols := CandidateNormalization.columns wide
  have layout : cols = 136 ∨ cols = 264 := by cases wide <;> decide
  obtain ⟨t, published, words⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (OriginalPublish.execute rest 107712 cols g2)
    (OriginalPublish.safe rest 107712 cols layout g2 b
      (fits ("vselect_scatter_8",107712) (by simp [requiredPorts]))
      (fits ("out",107712) (by simp [requiredPorts])))
    (OriginalPublish.frame rest 107712 cols g2)
    (OriginalPublish.words rest 107712 cols layout g2 (store16 zero16) p2)
  exact ⟨t, t0.concat (t1.concat (t2.concat published.trace)), words⟩

#axiomsClean narrow_group
#axiomsClean wide_group
#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean run_group
#axiomsClean run_original

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalWhole

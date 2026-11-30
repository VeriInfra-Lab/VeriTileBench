import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.NormalizedValues
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalPolynomialStages
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ReductionModel (model)
open OriginalPolynomialStages (scratch)

noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 24500

def input (g : Fin 4) : RegionName := scratch "vlerp" (g.val * 2 + 1)

def norm (g : Fin 4) : RegionName := scratch "vlinalg_vector_norm" g.val

def clamp (g : Fin 4) : RegionName := scratch "vclamp" g.val

def output (g : Fin 4) : RegionName := scratch "vdiv" g.val

def index (g : Fin 4) : Nat := g.val * 25 + 3

def stem (i : Nat) : String := "r" ++ toString i

def code (g : Fin 4) : List ComputeStmt :=
  StageSources.originalStages[index g]! ++
    (StageSources.originalStages[index g + 1]! ++ StageSources.originalStages[index g + 2]!)

def candidateCode : List ComputeStmt :=
  StageSources.candidateStages[2]! ++ (StageSources.candidateStages[3]! ++ StageSources.candidateStages[4]!)

def originalWindows (g : Fin 4) : List (RegionName × Nat) := [(norm g,1),(clamp g,1),(output g,32768)]

def candidateWindows : List (RegionName × Nat) :=
  [("candidate_vlinalg_vector_norm",4),("candidate_vclamp",4),("candidate_vdiv",131072)]

theorem norm_exact (g : Fin 4) :
    (FirstNorm.Original.originalCode (stem (index g)) (input g) (norm g)).surfaceBody =
      StageSources.originalStages[index g]! := by
  fin_cases g <;> rfl

theorem clamp_exact (g : Fin 4) :
    (FirstClamp.Original.originalCode (stem (index g + 1)) (norm g) (clamp g)).surfaceBody =
      StageSources.originalStages[index g + 1]! := by
  fin_cases g <;> rfl

theorem divide_exact (g : Fin 4) :
    (Normalize.Original.originalCode (stem (index g + 2)) (input g) (clamp g) (output g) 32768).surfaceBody =
      StageSources.originalStages[index g + 2]! := by
  fin_cases g <;> rfl

theorem input_ne_norm (g : Fin 4) : input g ≠ norm g := by fin_cases g <;> decide
theorem input_ne_clamp (g : Fin 4) : input g ≠ clamp g := by fin_cases g <;> decide

structure OriginalBounds (b : RegionName → Nat) (g : Fin 4) : Prop where
  inputFits : 32768 ≤ b (input g)
  normFits : 1 ≤ b (norm g)
  clampFits : 1 ≤ b (clamp g)
  outputFits : 32768 ≤ b (output g)

structure CandidateBounds (b : RegionName → Nat) : Prop where
  inputFits : 131072 ≤ b "candidate_vlerp_1"
  normFits : 4 ≤ b "candidate_vlinalg_vector_norm"
  clampFits : 4 ≤ b "candidate_vclamp"
  outputFits : 131072 ≤ b "candidate_vdiv"

def originalAt (g : Fin 4) (stageIndex width : Nat) : List ComputeStmt :=
  (FirstNorm.Original.originalCode (stem (stageIndex)) (input g) (norm g)).surfaceBody ++
    ((FirstClamp.Original.originalCode (stem (stageIndex + 1)) (norm g) (clamp g)).surfaceBody ++
      (Normalize.Original.originalCode (stem (stageIndex + 2)) (input g) (clamp g) (output g) width).surfaceBody)

private def candidateAt (width : Nat) : List ComputeStmt :=
  (FirstNorm.candidateCode 4).surfaceBody ++
    ((FirstClamp.candidateCode 4).surfaceBody ++ (Normalize.candidateCode width).surfaceBody)

private def originalWritesAt (g : Fin 4) (width : Nat) : List (RegionName × Nat) :=
  [(norm g,1),(clamp g,1),(output g,width)]

private def candidateWritesAt (width : Nat) : List (RegionName × Nat) :=
  [("candidate_vlinalg_vector_norm",4),("candidate_vclamp",4),("candidate_vdiv",width)]

attribute [local irreducible] FirstNorm.Original.runOriginal FirstClamp.Original.runOriginal
  Normalize.Original.runOriginal in
private theorem original_run_at {α : Type} [Inhabited α] (M : Algebra α)
    (bounds : RegionName → Nat) (g : Fin 4) (fit : OriginalBounds bounds g) (s : State α)
    (stageIndex width : Nat) (outputFit : width ≤ bounds (output g)) :
    ∃ n c z,
      Trace (model M) bounds (originalAt g stageIndex width) s z ∧ Frames (originalWritesAt g width) s z ∧
      n = (FirstNorm.Original.runOriginal M (stem (stageIndex)) (input g) (norm g) s).val ∧
      c = (FirstClamp.Original.runOriginal (model M) (stem (stageIndex + 1)) (norm g) (clamp g) n).val ∧
      z = (Normalize.Original.runOriginal (model M) (stem (stageIndex + 2))
        (input g) (clamp g) (output g) width c).val := by
  let n := FirstNorm.Original.runOriginal M (stem (stageIndex)) (input g) (norm g) s
  let c := FirstClamp.Original.runOriginal (model M) (stem (stageIndex + 1)) (norm g) (clamp g) n.val
  let z := Normalize.Original.runOriginal (model M) (stem (stageIndex + 2)) (input g) (clamp g) (output g) width c.val
  have first : Trace (model M) bounds
      (FirstNorm.Original.originalCode (stem (stageIndex)) (input g) (norm g)).surfaceBody s n.val :=
    ⟨n.property,FirstNorm.Original.safeOriginal M (stem (stageIndex)) (input g) (norm g) s bounds
      (by simpa only [Nat.one_mul] using fit.inputFits) fit.normFits⟩
  have second : Trace (model M) bounds
      (FirstClamp.Original.originalCode (stem (stageIndex + 1)) (norm g) (clamp g)).surfaceBody n.val c.val :=
    ⟨c.property,FirstClamp.Original.safeOriginal (model M) (stem (stageIndex + 1)) (norm g) (clamp g)
      n.val bounds fit.normFits fit.clampFits⟩
  have third : Trace (model M) bounds
      (Normalize.Original.originalCode (stem (stageIndex + 2)) (input g) (clamp g) (output g) width).surfaceBody c.val z.val :=
    ⟨z.property,Normalize.Original.safeOriginal (model M) (stem (stageIndex + 2)) (input g) (clamp g) (output g)
      width c.val bounds fit.inputFits fit.clampFits outputFit⟩
  refine ⟨n.val,c.val,z.val,first.concat (second.concat third),?_,rfl,rfl,rfl⟩
  intro r i outside
  have lastFrame := Normalize.Original.frameOriginal (model M) (stem (stageIndex + 2))
    (input g) (clamp g) (output g) width c.val r i (outside (output g,width) (by simp [originalWritesAt]))
  have clampFrame := FirstClamp.Original.frameOriginal (model M) (stem (stageIndex + 1))
    (norm g) (clamp g) n.val r i (outside (clamp g,1) (by simp [originalWritesAt]))
  have normFrame := FirstNorm.Original.frameOriginal M (stem (stageIndex))
    (input g) (norm g) s r i (outside (norm g,1) (by simp [originalWritesAt]))
  exact lastFrame.trans (clampFrame.trans normFrame)

attribute [local irreducible] FirstNorm.runCandidate FirstClamp.runCandidate Normalize.runCandidate in
private theorem candidate_run_at {α : Type} [Inhabited α] (M : Algebra α)
    (bounds : RegionName → Nat) (fit : CandidateBounds bounds) (s : State α)
    (width : Nat) (outputFit : width ≤ bounds "candidate_vdiv") :
    ∃ n c z,
      Trace (model M) bounds (candidateAt width) s z ∧ Frames (candidateWritesAt width) s z ∧
      n = (FirstNorm.runCandidate M 4 s).val ∧
      c = (FirstClamp.runCandidate (model M) 4 n).val ∧
      z = (Normalize.runCandidate (model M) width c).val := by
  let n := FirstNorm.runCandidate M 4 s
  let c := FirstClamp.runCandidate (model M) 4 n.val
  let z := Normalize.runCandidate (model M) width c.val
  have first : Trace (model M) bounds (FirstNorm.candidateCode 4).surfaceBody s n.val :=
    ⟨n.property,FirstNorm.safeCandidate M 4 s bounds fit.inputFits fit.normFits⟩
  have second : Trace (model M) bounds (FirstClamp.candidateCode 4).surfaceBody n.val c.val :=
    ⟨c.property,FirstClamp.safeCandidate (model M) 4 n.val bounds fit.normFits fit.clampFits⟩
  have third : Trace (model M) bounds (Normalize.candidateCode width).surfaceBody c.val z.val :=
    ⟨z.property,Normalize.safeCandidate (model M) width c.val bounds fit.inputFits fit.clampFits outputFit⟩
  refine ⟨n.val,c.val,z.val,first.concat (second.concat third),?_,rfl,rfl,rfl⟩
  intro r i outside
  have lastFrame := Normalize.frameCandidate (model M) width c.val r i
    (outside ("candidate_vdiv",width) (by simp [candidateWritesAt]))
  have clampFrame := FirstClamp.frameCandidate (model M) 4 n.val r i
    (outside ("candidate_vclamp",4) (by simp [candidateWritesAt]))
  have normFrame := FirstNorm.frameCandidate M 4 s r i
    (outside ("candidate_vlinalg_vector_norm",4) (by simp [candidateWritesAt]))
  exact lastFrame.trans (clampFrame.trans normFrame)

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages
  FirstNorm.Original.runOriginal FirstClamp.Original.runOriginal Normalize.Original.runOriginal
  FirstNorm.runCandidate FirstClamp.runCandidate Normalize.runCandidate in
theorem normalized_slices_with_source {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (g : Fin 4) (oldFits : OriginalBounds bounds g) (newFits : CandidateBounds bounds)
    (s t : State α) (stageIndex : Nat) (source : List ComputeStmt)
    (oldCode : originalAt g stageIndex 32768 = source)
    (same : ∀ i < 32768, s.mem (input g) i = t.mem "candidate_vlerp_1" (g.val * 32768 + i)) :
    ∃ left right,
      Trace (model M) bounds source s left ∧
      Trace (model M) bounds candidateCode t right ∧
      Frames (originalWindows g) s left ∧ Frames candidateWindows t right ∧
      ∀ i < 32768, left.mem (output g) i = right.mem "candidate_vdiv" (g.val * 32768 + i) := by
  obtain ⟨on,oc,left,oldTrace,oldFrame,oldNorm,oldClamp,oldDivide⟩ :=
    original_run_at M bounds g oldFits s stageIndex 32768 oldFits.outputFits
  obtain ⟨nn,nc,right,newTrace,newFrame,newNorm,newClamp,newDivide⟩ :=
    candidate_run_at M bounds newFits t 131072 newFits.outputFits
  have newCode : candidateAt 131072 = candidateCode :=
    congrArg₂ List.append FirstNorm.candidate_source
      (congrArg₂ List.append FirstClamp.candidate_source Normalize.candidate_source)
  refine ⟨left,right,Eq.mp (congrArg (fun c => Trace (model M) bounds c s left) oldCode) oldTrace,
    Eq.mp (congrArg (fun c => Trace (model M) bounds c t right) newCode) newTrace,oldFrame,newFrame,?_⟩
  exact NormalizedValues.normalized_slice_regions M (stem (stageIndex)) (stem (stageIndex + 1))
    (stem (stageIndex + 2)) (input g) (norm g) (clamp g) (output g) (input_ne_norm g) (input_ne_clamp g)
    s on oc left t nn nc right oldNorm oldClamp oldDivide newNorm newClamp newDivide g same

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages
  FirstNorm.Original.runOriginal FirstClamp.Original.runOriginal Normalize.Original.runOriginal
  FirstNorm.runCandidate FirstClamp.runCandidate Normalize.runCandidate in
theorem normalized_slices {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (g : Fin 4) (oldFits : OriginalBounds bounds g) (newFits : CandidateBounds bounds)
    (s t : State α)
    (same : ∀ i < 32768, s.mem (input g) i = t.mem "candidate_vlerp_1" (g.val * 32768 + i)) :
    ∃ left right,
      Trace (model M) bounds (code g) s left ∧
      Trace (model M) bounds candidateCode t right ∧
      Frames (originalWindows g) s left ∧ Frames candidateWindows t right ∧
      ∀ i < 32768, left.mem (output g) i = right.mem "candidate_vdiv" (g.val * 32768 + i) := by
  exact normalized_slices_with_source M bounds g oldFits newFits s t (index g) (code g)
    (congrArg₂ List.append (norm_exact g) (congrArg₂ List.append (clamp_exact g) (divide_exact g))) same

#axiomsClean norm_exact
#axiomsClean clamp_exact
#axiomsClean divide_exact
#axiomsClean normalized_slices_with_source
#axiomsClean normalized_slices

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks

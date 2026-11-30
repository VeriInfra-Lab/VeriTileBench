import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.NormalizeBlocks

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.NormalizeBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks (input norm clamp output stem originalWindows candidateWindows
  OriginalBounds CandidateBounds originalAt normalized_slices_with_source)

noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 19000

def index (g : Fin 4) : Nat := g.val * 40 + 3

def code (g : Fin 4) : List ComputeStmt :=
  StageSources.originalStages[index g]! ++
    (StageSources.originalStages[index g + 1]! ++ StageSources.originalStages[index g + 2]!)

def candidateCode : List ComputeStmt :=
  StageSources.candidateStages[2]! ++ (StageSources.candidateStages[3]! ++ StageSources.candidateStages[4]!)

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

private theorem candidate_source :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.candidateCode = candidateCode := rfl

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages in
theorem normalized_slices {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (g : Fin 4) (oldFits : OriginalBounds bounds g) (newFits : CandidateBounds bounds) (s t : State α)
    (same : ∀ i < 32768, s.mem (input g) i = t.mem "candidate_vlerp_1" (g.val * 32768 + i)) :
    ∃ left right,
      Trace (ReductionModel.model M) bounds (code g) s left ∧
      Trace (ReductionModel.model M) bounds candidateCode t right ∧
      Frames (originalWindows g) s left ∧ Frames candidateWindows t right ∧
      ∀ i < 32768, left.mem (output g) i = right.mem "candidate_vdiv" (g.val * 32768 + i) := by
  have oldCode : originalAt g (index g) 32768 = code g :=
    congrArg₂ List.append (norm_exact g) (congrArg₂ List.append (clamp_exact g) (divide_exact g))
  obtain ⟨left, right, ranOld, ranNew, frameOld, frameNew, words⟩ :=
    normalized_slices_with_source M bounds g oldFits newFits s t (index g) (code g) oldCode same
  refine ⟨left, right, ranOld, ?_, frameOld, frameNew, words⟩
  exact Eq.mp (congrArg (fun c => Trace (ReductionModel.model M) bounds c t right) candidate_source) ranNew

#axiomsClean norm_exact
#axiomsClean clamp_exact
#axiomsClean divide_exact
#axiomsClean candidate_source
#axiomsClean normalized_slices

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.NormalizeBlocks

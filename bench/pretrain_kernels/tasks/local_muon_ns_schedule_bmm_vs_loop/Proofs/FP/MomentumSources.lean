import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MomentumBlocks

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.MomentumBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open LaterMomentum (previous next computed input)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks (Bounds LaterGroupOutcome ZeroAfter zeroWord
  candidateResult candidateResultAt candidateWrites originalWrites)


noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

def registerStem (g : Fin 4) (offset : Nat) : String := "r" ++ toString (g.val * 40 + offset)

def stagedOriginalCode (g : Fin 4) : List ComputeStmt :=
  StageSources.originalStages[g.val * 40]! ++
    (StageSources.originalStages[g.val * 40 + 1]! ++ StageSources.originalStages[g.val * 40 + 2]!)

def originalCode (g : Fin 4) : List ComputeStmt :=
  if g.val = 0 then
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalCode 0
  else stagedOriginalCode g

def candidateCode : List ComputeStmt := StageSources.candidateStages[0]! ++ StageSources.candidateStages[1]!

private theorem first_source :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalCode 0 =
      stagedOriginalCode 0 := rfl

theorem staged_source (g : Fin 4) : originalCode g = stagedOriginalCode g := by
  by_cases zero : g.val = 0
  · have same : g = 0 := Fin.ext zero
    subst g
    exact first_source
  · simp only [originalCode, if_neg zero]

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateCode = candidateCode := rfl

private theorem later_accumulate_source (g : Fin 4) (nonzero : g.val ≠ 0) :
    (LaterMomentum.accumulateSource 32768 (registerStem g 0) g (previous g) (computed g)).surfaceBody =
      StageSources.originalStages[g.val * 40]! := by
  fin_cases g
  · exact (nonzero rfl).elim
  · rfl
  · rfl
  · rfl

private theorem later_scatter_source (g : Fin 4) (nonzero : g.val ≠ 0) :
    (OriginalEpilogueScatter.source 131072 (registerStem g 1) g (previous g) (computed g) (next g)).surfaceBody =
      StageSources.originalStages[g.val * 40 + 1]! := by
  fin_cases g
  · exact (nonzero rfl).elim
  · rfl
  · rfl
  · rfl

private theorem later_interpolate_source (g : Fin 4) (nonzero : g.val ≠ 0) :
    (LaterMomentum.interpolateSource 32768 (registerStem g 2) g (next g) (input g)).surfaceBody =
      StageSources.originalStages[g.val * 40 + 2]! := by
  fin_cases g
  · exact (nonzero rfl).elim
  · rfl
  · rfl
  · rfl

theorem original_later_source (g : Fin 4) (nonzero : g.val ≠ 0) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.laterCodeAt (registerStem g) g 32768 131072 = originalCode g := by
  rw [staged_source]
  exact congrArg₂ List.append (later_accumulate_source g nonzero)
    (congrArg₂ List.append (later_scatter_source g nonzero) (later_interpolate_source g nonzero))

#axiomsClean first_source
#axiomsClean staged_source
#axiomsClean candidate_source
#axiomsClean original_later_source

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.MomentumBlocks

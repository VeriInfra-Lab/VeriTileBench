import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateGram
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateSquareAffine
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateRectangularUpdate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalPolynomialStages

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidatePolynomialStages

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open OriginalPolynomialStages (scratch)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17500000

def index (iteration : Fin 5) : Nat := iteration.val * 3 + 5

def input (iteration : Fin 5) : RegionName :=
  if iteration.val = 0 then "candidate_vdiv"
  else scratch "candidate_vbaddbmm" (iteration.val * 2 - 1)

def gramOutput (iteration : Fin 5) : RegionName := scratch "candidate_vbmm" iteration.val

def squareOutput (iteration : Fin 5) : RegionName := scratch "candidate_vbaddbmm" (iteration.val * 2)

def updateOutput (iteration : Fin 5) : RegionName := scratch "candidate_vbaddbmm" (iteration.val * 2 + 1)

def gram (iteration : Fin 5) : ComputeKernel :=
  CandidateGram.Parameterized.source ("r" ++ toString (index iteration))
    (input iteration) (gramOutput iteration)

def square (iteration : Fin 5) : ComputeKernel :=
  CandidateSquareAffine.Parameterized.source ("r" ++ toString (index iteration + 1))
    (gramOutput iteration) (squareOutput iteration)

def update (iteration : Fin 5) : ComputeKernel :=
  CandidateRectangularUpdate.Parameterized.source ("r" ++ toString (index iteration + 2))
    (squareOutput iteration) (input iteration) (updateOutput iteration)

theorem gram_exact (iteration : Fin 5) :
    (gram iteration).surfaceBody = StageSources.candidateStages[index iteration]! := by
  fin_cases iteration <;> rfl

#axiomsClean gram_exact

theorem square_exact (iteration : Fin 5) :
    (square iteration).surfaceBody = StageSources.candidateStages[index iteration + 1]! := by
  fin_cases iteration <;> rfl

#axiomsClean square_exact

theorem update_exact (iteration : Fin 5) :
    (update iteration).surfaceBody = StageSources.candidateStages[index iteration + 2]! := by
  fin_cases iteration <;> rfl

#axiomsClean update_exact

theorem input_next (iteration : Fin 4) :
    input iteration.succ = updateOutput iteration.castSucc := by
  fin_cases iteration <;> decide

#axiomsClean input_next

structure IterationBounds (bounds : RegionName → Nat) (k : Fin 5) : Prop where
  inputFits : 131072 ≤ bounds (input k)
  gramFits : 65536 ≤ bounds (gramOutput k)
  squareFits : 65536 ≤ bounds (squareOutput k)
  updateFits : 131072 ≤ bounds (updateOutput k)

theorem input_ne_gram (k : Fin 5) : input k ≠ gramOutput k := by
  fin_cases k <;> decide

theorem gram_ne_square (k : Fin 5) : gramOutput k ≠ squareOutput k := by
  fin_cases k <;> decide

theorem input_ne_square (k : Fin 5) : input k ≠ squareOutput k := by
  fin_cases k <;> decide

theorem input_ne_update (k : Fin 5) : input k ≠ updateOutput k := by
  fin_cases k <;> decide

theorem square_ne_update (k : Fin 5) : squareOutput k ≠ updateOutput k := by
  fin_cases k <;> decide

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidatePolynomialStages

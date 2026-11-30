import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalSquareAffine
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalRectangularUpdate

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalPolynomialStages

open VeriTile Triton

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000

def scratch (base : String) (index : Nat) : RegionName :=
  if index = 0 then ⟨base⟩ else ⟨base ++ "_" ++ toString index⟩

def index (group : Fin 4) (iteration : Fin 5) : Nat :=
  group.val * 25 + iteration.val * 3 + 6

def input (group : Fin 4) (iteration : Fin 5) : RegionName :=
  if iteration.val = 0 then scratch "vdiv" group.val
  else scratch "vaddmm" (group.val * 10 + iteration.val * 2 - 1)

def gramOutput (group : Fin 4) (iteration : Fin 5) : RegionName :=
  scratch "vmm" (group.val * 5 + iteration.val)

def squareOutput (group : Fin 4) (iteration : Fin 5) : RegionName :=
  scratch "vaddmm" (group.val * 10 + iteration.val * 2)

def updateOutput (group : Fin 4) (iteration : Fin 5) : RegionName :=
  scratch "vaddmm" (group.val * 10 + iteration.val * 2 + 1)

def gram (group : Fin 4) (iteration : Fin 5) : ComputeKernel :=
  OriginalGram.Parameterized.source ("r" ++ toString (index group iteration))
    (input group iteration) (gramOutput group iteration)

def square (group : Fin 4) (iteration : Fin 5) : ComputeKernel :=
  OriginalSquareAffine.Parameterized.source ("r" ++ toString (index group iteration + 1))
    (gramOutput group iteration) (squareOutput group iteration)

def update (group : Fin 4) (iteration : Fin 5) : ComputeKernel :=
  OriginalRectangularUpdate.Parameterized.source ("r" ++ toString (index group iteration + 2))
    (squareOutput group iteration) (input group iteration) (updateOutput group iteration)

theorem input_next (group : Fin 4) (iteration : Fin 4) :
    input group iteration.succ = updateOutput group iteration.castSucc := by
  fin_cases group <;> fin_cases iteration <;> decide

theorem gram_preserves_input (group : Fin 4) (iteration : Fin 5) :
    input group iteration ≠ gramOutput group iteration := by
  fin_cases group <;> fin_cases iteration <;> decide

theorem square_preserves_input (group : Fin 4) (iteration : Fin 5) :
    input group iteration ≠ squareOutput group iteration := by
  fin_cases group <;> fin_cases iteration <;> decide

theorem gram_exact (group : Fin 4) (iteration : Fin 5) :
    (gram group iteration).surfaceBody = StageSources.originalStages[index group iteration]! := by
  fin_cases group <;> fin_cases iteration <;> rfl

theorem square_exact (group : Fin 4) (iteration : Fin 5) :
    (square group iteration).surfaceBody = StageSources.originalStages[index group iteration + 1]! := by
  fin_cases group <;> fin_cases iteration <;> rfl

theorem update_exact (group : Fin 4) (iteration : Fin 5) :
    (update group iteration).surfaceBody = StageSources.originalStages[index group iteration + 2]! := by
  fin_cases group <;> fin_cases iteration <;> rfl

#axiomsClean gram_exact
#axiomsClean square_exact
#axiomsClean update_exact
#axiomsClean input_next
#axiomsClean gram_preserves_input
#axiomsClean square_preserves_input

end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalPolynomialStages

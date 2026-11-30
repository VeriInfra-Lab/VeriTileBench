import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateGram

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GramStages

open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop

set_option maxRecDepth 28000
set_option maxHeartbeats 18000000

def scratch (base : String) (i : Nat) : RegionName :=
  if i = 0 then ⟨base⟩ else ⟨base ++ "_" ++ toString i⟩

def originalIndex (g : Fin 4) (k : Fin 10) : Nat := 40 * g.val + 3 * k.val + 6
def candidateIndex (k : Fin 10) : Nat := 3 * k.val + 5

def originalInput (g : Fin 4) (k : Fin 10) : RegionName :=
  if k.val = 0 then scratch "vdiv" g.val
  else scratch "vaddmm" (20 * g.val + 2 * k.val - 1)

def candidateInput (k : Fin 10) : RegionName :=
  if k.val = 0 then "candidate_vdiv" else scratch "candidate_vbaddbmm" (2 * k.val - 1)

def originalOutput (g : Fin 4) (k : Fin 10) : RegionName :=
  scratch "vmm" (10 * g.val + k.val)

def candidateOutput (k : Fin 10) : RegionName := scratch "candidate_vbmm" k.val

def original (g : Fin 4) (k : Fin 10) : ComputeKernel :=
  OriginalGram.Parameterized.source ("r" ++ toString (originalIndex g k))
    (originalInput g k) (originalOutput g k)

def candidate (k : Fin 10) : ComputeKernel :=
  CandidateGram.Parameterized.source ("r" ++ toString (candidateIndex k))
    (candidateInput k) (candidateOutput k)

theorem original_source (g : Fin 4) (k : Fin 10) :
    (original g k).surfaceBody = StageSources.originalStages[originalIndex g k]! := by
  fin_cases g <;> fin_cases k <;> rfl

theorem candidate_source (k : Fin 10) :
    (candidate k).surfaceBody = StageSources.candidateStages[candidateIndex k]! := by
  fin_cases k <;> rfl

#axiomsClean original_source
#axiomsClean candidate_source

end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GramStages

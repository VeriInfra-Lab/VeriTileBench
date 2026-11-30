import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def sample : interface.Inputs :=
  fun i=>Fin.cases (fun _=>negZero) (Fin.cases (fun _=>posZero) (fun j=>Fin.elim0 j)) i

def seed : State Word where
  mem := fun r _=>
    if r="parameter0" then Cell.mk .real negZero
    else if r="input0" then Cell.mk .bf16 posZero
    else Cell.mk .nat 0
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

theorem sample_typed : interface.InputCells sample seed := by
  intro i j _
  fin_cases i
  · change seed.mem "parameter0" (TileShape.linearIndex [16384] j)=Cell.mk .real negZero
    simp [seed]
  · change seed.mem "input0" (TileShape.linearIndex [16384] j)=Cell.mk .bf16 posZero
    simp [seed]

#axiomsClean sample_typed
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

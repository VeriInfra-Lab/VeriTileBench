import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_optimized.IO
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.DerivationExecution
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_optimized.Proofs.FP.ExecutionFailure
import VeriTile.Triton.Core.Reshape

namespace VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.FailureWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.FusedRouteBias.Rows17 (optimized_original_failure optimized_candidate_failure)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

abbrev interface := IO.FP.io Value32

def bounds (r : RegionName) : Nat := if r ∈ interface.buffers then 2176 else 0

def vals : interface.Inputs := by
  intro i
  have zero : i=(0 : Fin 1) := Fin.eq_zero i
  subst i
  exact fun _=>FP.Value.zero .fp32

def initial : State Value32 where
  mem := fun _ _=>Cell.mk .real (FP.Value.zero .fp32)
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun dtype _ _=>defaultValue dtype

theorem input_cells : interface.InputCells vals initial := by
  intro i j _
  have zero : i=(0 : Fin 1) := Fin.eq_zero i
  subst i
  rfl

private theorem inputFits (i : Fin interface.inputs.length) :
    TileShape.product interface.inputs[i].shape ≤ bounds interface.inputs[i].buf := by
  fin_cases i <;> decide +kernel

private theorem outputFits (i : Fin interface.outputs.length) :
    TileShape.product interface.outputs[i].shape ≤ bounds interface.outputs[i].buf := by
  fin_cases i <;> decide +kernel

private theorem scratchFits (i : Fin interface.scratch.length) :
    TileShape.product interface.scratch[i].shape ≤ bounds interface.scratch[i].buf := by
  fin_cases i <;> decide +kernel

theorem bounded : interface.InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r absent
    simp [bounds,absent]
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (inputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (outputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (scratchFits i)

theorem original_fails (rest : Algebra Value32) :
    runSchedule [{kernel := Kernels.original, backend := selected rest, pids := fun _=>0}] initial=none := by
  simp only [runSchedule_singleton,Invocation.run,FP.Structural.exec]
  exact optimized_original_failure rest _

theorem candidate_fails (rest : Algebra Value32) :
    runSchedule [{kernel := Kernels.candidate, backend := selected rest, pids := fun _=>0}] initial=none := by
  simp only [runSchedule_singleton,Invocation.run,FP.Structural.exec]
  exact optimized_candidate_failure rest _

theorem code_lengths_distinct : Kernels.original.surfaceBody.length ≠ Kernels.candidate.surfaceBody.length := by
  decide +kernel

#axiomsClean input_cells
#axiomsClean bounded
#axiomsClean original_fails
#axiomsClean candidate_fails
#axiomsClean code_lengths_distinct
end
end VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.FailureWitness

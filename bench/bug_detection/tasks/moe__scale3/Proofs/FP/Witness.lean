import bench.bug_detection.tasks.moe__s16.Proofs.FP.WitnessData
import bench.bug_detection.tasks.moe__scale3.IO
namespace VeriTile.Bench.BugDetection.moe__scale3.FPWitness
open VeriTile Triton FP.Structural FP.MoEPacked
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 12500000

abbrev interface := IO.FP.io Carrier

def capacityBounds (r : RegionName) := if r ∈ interface.buffers then capacity 16 r else 0

def vals : interface.Inputs :=
  Fin.cases (fun j=>value16 (inputValue "x" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "router" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "gate" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "up" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "down" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "shared_gate" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "shared_up" j.1.val)) (Fin.cases (fun j=>value16 (inputValue "shared_down" j.1.val)) (fun i=>Fin.elim0 i))))))))

theorem inputs : interface.InputCells vals witnessInitial := by
  intro port j _
  fin_cases port
  · change witnessInitial.mem "x" (TileShape.linearIndex [32768] j) =
      Cell.mk .bf16 (value16 (inputValue "x" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "router" (TileShape.linearIndex [262144] j) =
      Cell.mk .bf16 (value16 (inputValue "router" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "gate" (TileShape.linearIndex [167772160] j) =
      Cell.mk .bf16 (value16 (inputValue "gate" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "up" (TileShape.linearIndex [167772160] j) =
      Cell.mk .bf16 (value16 (inputValue "up" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "down" (TileShape.linearIndex [167772160] j) =
      Cell.mk .bf16 (value16 (inputValue "down" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "shared_gate" (TileShape.linearIndex [1048576] j) =
      Cell.mk .bf16 (value16 (inputValue "shared_gate" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "shared_up" (TileShape.linearIndex [1048576] j) =
      Cell.mk .bf16 (value16 (inputValue "shared_up" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change witnessInitial.mem "shared_down" (TileShape.linearIndex [1048576] j) =
      Cell.mk .bf16 (value16 (inputValue "shared_down" j.1.val))
    simp only [witnessInitial,witnessMemory,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem fit : Fits 16 capacityBounds := by
  constructor <;> decide +kernel

private theorem inputFits (port : Fin interface.inputs.length) :
    TileShape.product interface.inputs[port].shape ≤ capacityBounds interface.inputs[port].buf := by
  fin_cases port <;> decide +kernel
private theorem outputFits (port : Fin interface.outputs.length) :
    TileShape.product interface.outputs[port].shape ≤ capacityBounds interface.outputs[port].buf := by
  fin_cases port <;> decide +kernel
private theorem scratchFits (port : Fin interface.scratch.length) :
    TileShape.product interface.scratch[port].shape ≤ capacityBounds interface.scratch[port].buf := by
  fin_cases port <;> decide +kernel

theorem bounded : interface.InBounds capacityBounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    simp only [capacityBounds,if_neg outside]
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (inputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (outputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (scratchFits i)

#axiomsClean inputs
#axiomsClean fit
#axiomsClean bounded
end
end VeriTile.Bench.BugDetection.moe__scale3.FPWitness

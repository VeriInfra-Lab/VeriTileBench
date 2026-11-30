import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Words
import bench.pretrain_kernels.tasks.te_fused_attn_mla.IO

namespace VeriTile.Bench.PretrainKernels.te_fused_attn_mla.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.TEMlaPair
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

abbrev interface := IO.FP.io Carrier

def sampleCells (r : RegionName) (i : Nat) : Cell Carrier :=
  Cell.mk .bf16 (value16 (if r="input0" then queryInput i else one16))

def initial : State Carrier where
  mem := sampleCells
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun dtype _ _=>defaultValue dtype

def bounds (r : RegionName) : Nat := if r ∈ interface.buffers then 196608 else 0

def vals : interface.Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j=>value16 (queryInput j.1.val)
  · exact fun _=>value16 one16
  · exact fun _=>value16 one16

theorem inputs : interface.InputCells vals initial := by
  intro i j _
  fin_cases i
  · change initial.mem "input0" (TileShape.linearIndex [196608] j)=Cell.mk .bf16 (value16 (queryInput j.1.val))
    simp [initial,sampleCells,TileShape.linearIndex,TileShape.product]
  · rfl
  · rfl

private theorem inputFits (i : Fin interface.inputs.length) :
    TileShape.product interface.inputs[i].shape ≤ bounds interface.inputs[i].buf := by
  fin_cases i <;> decide +kernel
private theorem outputFits (o : Fin interface.outputs.length) :
    TileShape.product interface.outputs[o].shape ≤ bounds interface.outputs[o].buf := by
  fin_cases o <;> decide +kernel
private theorem scratchFits (k : Fin interface.scratch.length) :
    TileShape.product interface.scratch[k].shape ≤ bounds interface.scratch[k].buf := by
  fin_cases k <;> decide +kernel

theorem bounded : interface.InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r absent
    simp only [bounds,if_neg absent]
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (inputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (outputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (scratchFits i)

theorem initial_q (i : Fin 192) :
    (initial.mem "input0" i.val).read .bf16=value16 (queryWord i.val) := by
  change value16 (queryInput i.val)=_
  simp only [queryInput,Nat.mod_eq_of_lt i.isLt]
theorem initial_k (i : Nat) : (initial.mem "input1" i).read .bf16=value16 oneBF := rfl
theorem initial_v (i : Nat) : (initial.mem "input2" i).read .bf16=value16 one16 := rfl

#axiomsClean inputs
#axiomsClean bounded
#axiomsClean initial_q
#axiomsClean initial_k
#axiomsClean initial_v
end
end VeriTile.Bench.PretrainKernels.te_fused_attn_mla.FPWitness

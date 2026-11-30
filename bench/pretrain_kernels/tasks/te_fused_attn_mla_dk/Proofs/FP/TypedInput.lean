import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientSample
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.IO
namespace VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dk.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.TEMlaPair VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

abbrev interface := IO.FP.io Carrier

abbrev initial := gradientInitial
abbrev bounds := gradientBounds

theorem regions_exact : interface.buffers=gradientRegions := rfl

def vals : interface.Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))
  · exact fun j=>value16 (queryInput j.1.val)
  · exact fun _=>value16 one16
  · exact fun _=>value16 one16
  · exact fun _=>value16 zero16

theorem inputs : interface.InputCells vals initial := by
  intro i j _
  fin_cases i
  · change initial.mem "input0" (TileShape.linearIndex [196608] j)=Cell.mk .bf16 (value16 (queryInput j.1.val))
    simp [gradientInitial,gradientSampleCells,TileShape.linearIndex,TileShape.product]
  · rfl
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
    rw [regions_exact] at absent
    simp only [gradientBounds,if_neg absent]
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (inputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (outputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (scratchFits i)

#axiomsClean inputs
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dk.FPWitness

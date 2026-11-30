import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientInputs
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

def gradientSampleCells (r : RegionName) (i : Nat) : Cell Carrier :=
  Cell.mk .bf16 (value16 (if r="input0" then queryInput i else if r="input3" then zero16 else one16))

def gradientInitial : State Carrier where
  mem := gradientSampleCells
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun dtype _ _=>defaultValue dtype

theorem gradient_inputs : GradientInputs gradientInitial where
  q := fun _=>rfl
  k := fun _=>rfl
  v := fun _=>rfl
  upstream := fun _=>rfl

#axiomsClean gradient_inputs
end
end VeriTile.Triton.FP.TEMlaPair.Forward

import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ForwardInputs

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 zero16)
noncomputable section

def witnessState : State Carrier where
  mem := fun r i => Cell.mk .bf16 (value16
    (if r="input0" then qUniform
     else if r="input1" then kUniform
     else if r="input2" then valueInput i
     else zero16))
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem witness_inputs : ForwardInputs witnessState := by
  constructor <;> intro i <;> apply read_cell <;> rfl

theorem witness_initialized (kernel : ComputeKernel) (M : Algebra Carrier) :
    (⟨kernel,M,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ : Invocation Carrier).initial witnessState =
      witnessState := rfl

theorem witness_output_distinct :
    Cell.mk .bf16 (value16 (resultWord Bool.false)) ≠
      Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  intro e
  have w := congrArg (fun c : Cell Carrier => (c.read .bf16).1.bits.toNat) e
  change 0x3f80=0x0000 at w
  omega

#axiomsClean witness_inputs
#axiomsClean witness_output_distinct
end
end VeriTile.Triton.FP.BaddbmmMask

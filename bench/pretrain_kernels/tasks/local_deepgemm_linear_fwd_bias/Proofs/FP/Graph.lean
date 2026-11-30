import bench.pretrain_kernels.tasks.local_triton_matmul.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.Kernels

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.Carrier
abbrev model := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.model

theorem block_index (z : Nat) (hz : z<524288) :
    (z/262144%2)*262144+(z/2048%128)*2048+z%2048=z := by
  have hblock : z/262144<2 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hz
  rw [Nat.mod_eq_of_lt hblock]
  have divs : z/262144=z/2048/128 := by
    simpa only [show 2048*128=262144 by decide] using (Nat.div_div_eq_div_mul z 2048 128).symm
  rw [divs]
  calc
    z/2048/128*262144+(z/2048%128)*2048+z%2048 =
      (z/2048/128*128+z/2048%128)*2048+z%2048 := by ring
    _ = z := by
      have h : z/2048/128*128+z/2048%128=z/2048 := by
        simpa only [Nat.mul_comm] using Nat.div_add_mod (z/2048) 128
      rw [h]
      simpa only [Nat.mul_comm] using Nat.div_add_mod z 2048

theorem matrix_input_index (row : Fin 256) (lane : Fin 2048) :
    ((row.val*2048+lane.val)/262144%2)*262144+
      ((row.val*2048+lane.val)/2048%128)*2048+(row.val*2048+lane.val)%2048 =
      row.val%256*2048+lane.val%2048 := by
  rw [block_index _ (by have hr:=row.isLt;have hl:=lane.isLt;omega)]
  rw [Nat.mod_eq_of_lt row.isLt,Nat.mod_eq_of_lt lane.isLt]

theorem matrix_input_index_normalized (row : Fin 256) (lane : Fin 2048) :
    ((row.val*2048+lane.val)/262144%2)*262144+
      ((row.val*2048+lane.val)/2048%128)*2048+lane.val%2048 =
      row.val%256*2048+lane.val%2048 := by
  simpa only [Nat.add_mod,Nat.mul_mod_right,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod] using matrix_input_index row lane

theorem copy_index (z : Fin 524288) :
    (z.val/262144%2)*262144+(z.val/2048%128)*2048+z.val%2048 =
      (z.val/2048%256)*2048+z.val%2048 := by
  rw [block_index _ z.isLt]
  have h : z.val/2048<256 := (Nat.div_lt_iff_lt_mul (by decide)).mpr z.isLt
  rw [Nat.mod_eq_of_lt h]
  simpa only [Nat.mul_comm] using (Nat.div_add_mod z.val 2048).symm

#axiomsClean block_index
#axiomsClean matrix_input_index
#axiomsClean matrix_input_index_normalized
#axiomsClean copy_index
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource (rows cols width : Nat) : ComputeKernel := VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.Kernels.original

abbrev original0 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original0 256 2048 2048 4194304

abbrev original1 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original1 256 2048 2048 2048

def original2 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vaddmm_ptr : RegionName := "vaddmm"
  triton {
    r2_row = tl.arange($(256))
    r2_col = tl.arange($(2048))
    r2_lane = tl.arange($(2048))
    r2_left = tl.load($(input0_ptr) + ((((((r2_row[:, None] * $(2048)) + r2_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r2_row[:, None] * $(2048)) + r2_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r2_row[:, None] * $(2048)) + r2_lane[None, :]) % $(2048))), dtype=tl.bfloat16)
    r2_right = tl.load($(vmul_ptr) + (((r2_col[None, :] % $(2048)) * $(2048)) + (r2_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value + tl.cast(tl.load($(vmul_1_ptr) + (r2_col[None, :] % $(2048)), dtype=tl.bfloat16), tl.float32) * 1.0
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(vaddmm_ptr) + ((r2_row[:, None] * $(2048)) + r2_col[None, :]), r2_value)
  }

def original2Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original2.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported]
  rfl
#axiomsClean original2Execution

def original3 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vaddmm_ptr : RegionName := "vaddmm"
  triton {
    z = tl.arange($(524288))
    value = tl.load($(vaddmm_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(2048)) % $(128)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

def original3Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original3.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported]
  rfl
#axiomsClean original3Execution

theorem original_stages : (originalSource 256 2048 2048).surfaceBody =
    (original0).surfaceBody ++ ((original1).surfaceBody ++ ((original2).surfaceBody ++ ((original3).surfaceBody))) := by rfl
#axiomsClean original_stages

def candidateSource (rows cols width : Nat) : ComputeKernel := VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.Kernels.candidate

abbrev candidate0 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate0 256 2048 2048 4194304

abbrev candidate1 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate1 256 2048 2048 2048

def candidate2 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r2_row = tl.arange($(256))
    r2_col = tl.arange($(2048))
    r2_lane = tl.arange($(2048))
    r2_left = tl.load($(input0_ptr) + ((((((r2_row[:, None] * $(2048)) + r2_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r2_row[:, None] * $(2048)) + r2_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r2_row[:, None] * $(2048)) + r2_lane[None, :]) % $(2048))), dtype=tl.bfloat16)
    r2_right = tl.load($(candidate_vmul_ptr) + (((r2_col[None, :] % $(2048)) * $(2048)) + (r2_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r2_row[:, None] * $(2048)) + r2_col[None, :]), r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate2.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported]
  rfl
#axiomsClean candidate2Execution

abbrev candidate3 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate3 256 2048 2048 2048

abbrev candidate4 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate4 256 2048 2048 524288

abbrev candidate5 := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate5 256 2048 2048 524288

def candidate6 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    z = tl.arange($(524288))
    value = tl.load($(candidate_vto_copy_1_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(2048)) % $(128)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

def candidate6Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate6.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported]
  rfl
#axiomsClean candidate6Execution

theorem candidate_stages : (candidateSource 256 2048 2048).surfaceBody =
    (candidate0).surfaceBody ++ ((candidate1).surfaceBody ++ ((candidate2).surfaceBody ++ ((candidate3).surfaceBody ++ ((candidate4).surfaceBody ++ ((candidate5).surfaceBody ++ ((candidate6).surfaceBody)))))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original2_same (rest : Algebra Carrier) (initial : State Carrier) :
    (original2Execution rest initial).val=(VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original2Execution rest 256 2048 2048 initial).val := by
  simp only [original2Execution,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original2Execution,matrix_input_index_normalized,copy_index]
#axiomsClean original2_same

theorem original2_run_eq (rest : Algebra Carrier) (initial : State Carrier) :
    run (model rest) original2.surfaceBody initial=
      run (model rest) (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original2 256 2048 2048).surfaceBody initial := by
  rw [(original2Execution rest initial).property,
    (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original2Execution rest 256 2048 2048 initial).property,original2_same]
#axiomsClean original2_run_eq

theorem original3_same (rest : Algebra Carrier) (initial : State Carrier) :
    (original3Execution rest initial).val=(VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original3Execution rest 256 2048 2048 524288 initial).val := by
  simp only [original3Execution,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original3Execution,matrix_input_index_normalized,copy_index]
#axiomsClean original3_same

theorem original3_run_eq (rest : Algebra Carrier) (initial : State Carrier) :
    run (model rest) original3.surfaceBody initial=
      run (model rest) (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original3 256 2048 2048 524288).surfaceBody initial := by
  rw [(original3Execution rest initial).property,
    (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original3Execution rest 256 2048 2048 524288 initial).property,original3_same]
#axiomsClean original3_run_eq

theorem candidate2_same (rest : Algebra Carrier) (initial : State Carrier) :
    (candidate2Execution rest initial).val=(VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate2Execution rest 256 2048 2048 initial).val := by
  simp only [candidate2Execution,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate2Execution,matrix_input_index_normalized,copy_index]
#axiomsClean candidate2_same

theorem candidate2_run_eq (rest : Algebra Carrier) (initial : State Carrier) :
    run (model rest) candidate2.surfaceBody initial=
      run (model rest) (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate2 256 2048 2048).surfaceBody initial := by
  rw [(candidate2Execution rest initial).property,
    (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate2Execution rest 256 2048 2048 initial).property,candidate2_same]
#axiomsClean candidate2_run_eq

theorem candidate6_same (rest : Algebra Carrier) (initial : State Carrier) :
    (candidate6Execution rest initial).val=(VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate6Execution rest 256 2048 2048 524288 initial).val := by
  simp only [candidate6Execution,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate6Execution,matrix_input_index_normalized,copy_index]
#axiomsClean candidate6_same

theorem candidate6_run_eq (rest : Algebra Carrier) (initial : State Carrier) :
    run (model rest) candidate6.surfaceBody initial=
      run (model rest) (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate6 256 2048 2048 524288).surfaceBody initial := by
  rw [(candidate6Execution rest initial).property,
    (VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate6Execution rest 256 2048 2048 524288 initial).property,candidate6_same]
#axiomsClean candidate6_run_eq

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original2_safe (rest : Algebra Carrier)  
    (bounds : RegionName → Nat) (hr0 : 256*2048≤bounds "input0") (hr1 : 2048*2048≤bounds "vmul") (hr2 : 2048≤bounds "vmul_1")
    (hw : 256*2048≤bounds "vaddmm") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original2.surfaceBody initial := by
  have old := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original2_safe rest 256 2048 2048 (by decide) (by decide) (by decide) bounds hr0 hr1 hr2 hw initial
  simpa [original2,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original2,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported,
    matrix_input_index_normalized,copy_index] using old
#axiomsClean original2_safe

theorem original3_safe (rest : Algebra Carrier)  
    (bounds : RegionName → Nat) (hr0 : 256*2048≤bounds "vaddmm")
    (hw : 524288≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original3.surfaceBody initial := by
  have old := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original3_safe rest 256 2048 2048 524288 (by decide) (by decide) (by decide) bounds hr0 hw initial
  simpa [original3,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original3,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported,
    matrix_input_index_normalized,copy_index] using old
#axiomsClean original3_safe

theorem candidate2_safe (rest : Algebra Carrier)  
    (bounds : RegionName → Nat) (hr0 : 256*2048≤bounds "input0") (hr1 : 2048*2048≤bounds "candidate_vmul")
    (hw : 256*2048≤bounds "candidate_vmm") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate2.surfaceBody initial := by
  have old := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate2_safe rest 256 2048 2048 (by decide) (by decide) (by decide) bounds hr0 hr1 hw initial
  simpa [candidate2,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate2,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported,
    matrix_input_index_normalized,copy_index] using old
#axiomsClean candidate2_safe

theorem candidate6_safe (rest : Algebra Carrier)  
    (bounds : RegionName → Nat) (hr0 : 256*2048≤bounds "candidate_vto_copy_1")
    (hw : 524288≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate6.surfaceBody initial := by
  have old := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate6_safe rest 256 2048 2048 524288 (by decide) (by decide) (by decide) bounds hr0 hw initial
  simpa [candidate6,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate6,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.dot_supported,
    matrix_input_index_normalized,copy_index] using old
#axiomsClean candidate6_safe

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev OriginalTrace := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.OriginalTrace

abbrev CandidateTrace := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.CandidateTrace

abbrev originalTrace := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.originalTrace

abbrev candidateTrace := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidateTrace

abbrev outputs_equal := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.outputs_equal

abbrev original_trace_frame := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original_trace_frame

abbrev candidate_trace_frame := VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate_trace_frame

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest 256 2048 2048 initial) :
    run (model rest) (originalSource 256 2048 2048).surfaceBody initial=some t.s3 := by
  rw [original_stages]
  rw [run_append]
  rw [t.h0]
  simp only [Option.bind_some]
  rw [run_append]
  rw [t.h1]
  simp only [Option.bind_some]
  rw [run_append]
  rw [original2_run_eq rest t.s1]
  rw [t.h2]
  simp only [Option.bind_some]
  rw [original3_run_eq rest t.s2]
  exact t.h3
#axiomsClean original_trace_run

theorem original_trace_safe (rest : Algebra Carrier) 
     (bounds : RegionName → Nat)
    (h0 : 2048*2048≤bounds "parameter0")
    (h1 : 2048≤bounds "parameter1")
    (h2 : 256*2048≤bounds "input0")
    (h3 : 2048*2048≤bounds "vmul")
    (h4 : 2048≤bounds "vmul_1")
    (h5 : 256*2048≤bounds "vaddmm")
    (h6 : 256*2048≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace rest 256 2048 2048 initial) :
    Safety.traceSafeList (model rest) bounds (originalSource 256 2048 2048).surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original0_safe rest 256 2048 2048 4194304 (by decide) (by decide) (by decide) bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.original1_safe rest 256 2048 2048 2048 (by decide) (by decide) (by decide) bounds h1 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest bounds h2 h3 h4 h5 t.s1,?_⟩
  intro z2 hz2
  rw [original2_run_eq rest t.s1] at hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact original3_safe rest bounds h5 h6 t.s2
#axiomsClean original_trace_safe

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest 256 2048 2048 initial) :
    run (model rest) (candidateSource 256 2048 2048).surfaceBody initial=some t.s6 := by
  rw [candidate_stages]
  rw [run_append]
  rw [t.h0]
  simp only [Option.bind_some]
  rw [run_append]
  rw [t.h1]
  simp only [Option.bind_some]
  rw [run_append]
  rw [candidate2_run_eq rest t.s1]
  rw [t.h2]
  simp only [Option.bind_some]
  rw [run_append]
  rw [t.h3]
  simp only [Option.bind_some]
  rw [run_append]
  rw [t.h4]
  simp only [Option.bind_some]
  rw [run_append]
  rw [t.h5]
  simp only [Option.bind_some]
  rw [candidate6_run_eq rest t.s5]
  exact t.h6
#axiomsClean candidate_trace_run

theorem candidate_trace_safe (rest : Algebra Carrier) 
     (bounds : RegionName → Nat)
    (h0 : 2048*2048≤bounds "parameter0")
    (h1 : 2048≤bounds "parameter1")
    (h2 : 256*2048≤bounds "input0")
    (h3 : 2048*2048≤bounds "candidate_vmul")
    (h4 : 2048≤bounds "candidate_vmul_1")
    (h5 : 256*2048≤bounds "candidate_vmm")
    (h6 : 2048≤bounds "candidate_vto_copy")
    (h7 : 256*2048≤bounds "candidate_vadd")
    (h8 : 256*2048≤bounds "candidate_vto_copy_1")
    (h9 : 256*2048≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace rest 256 2048 2048 initial) :
    Safety.traceSafeList (model rest) bounds (candidateSource 256 2048 2048).surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate0_safe rest 256 2048 2048 4194304 (by decide) (by decide) (by decide) bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate1_safe rest 256 2048 2048 2048 (by decide) (by decide) (by decide) bounds h1 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest bounds h2 h3 h5 t.s1,?_⟩
  intro z2 hz2
  rw [candidate2_run_eq rest t.s1] at hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate3_safe rest 256 2048 2048 2048 (by decide) (by decide) (by decide) bounds h4 h6 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate4_safe rest 256 2048 2048 524288 (by decide) (by decide) (by decide) bounds h5 h6 h7 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph.candidate5_safe rest 256 2048 2048 524288 (by decide) (by decide) (by decide) bounds h7 h8 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  exact candidate6_safe rest bounds h8 h9 t.s5
#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph

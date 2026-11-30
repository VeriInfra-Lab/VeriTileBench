import bench.pretrain_kernels.tasks.local_indices_to_multihot_probs.Proofs.FP.SourceGraph
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_indices_to_multihot_dprobs.Kernels
import bench.pretrain_kernels.tasks.local_indices_to_multihot_dprobs.IO
import Mathlib.Tactic.FinCases
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_wgrad.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.Carrier
abbrev model := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.model
abbrev value16 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.value16
abbrev sum16 := @VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.sum16
abbrev zeroValue := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.zeroValue
abbrev cast_same := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.cast_same
abbrev sum_supported := @VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.sum_supported
abbrev index := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index
abbrev index_eq := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index_eq

def positiveZero : FP.Value .bf16 := FP.Value.ofBits .bf16 0x0000
def negativeZero : FP.Value .bf16 := FP.Value.ofBits .bf16 0x8000

/-- The positive-divisor signed remainder used by the unchanged Triton source. -/
theorem triton_rem17 (x : Int) :
    x-(if x<0 then -(17*(-x/17)) else 17*(x/17))=Int.tmod x 17 := by
  rw [Int.tmod_def,Int.tdiv_cases]
  by_cases hx : x<0
  · simp [hx,show ¬0≤x by omega,Int.mul_neg]
  · simp [hx,show 0≤x by omega]

theorem zeros_distinct : value16 negativeZero≠value16 positiveZero := by decide +kernel

theorem zero_value (rest : Algebra Carrier) : zeroValue rest=value16 positiveZero := by
  unfold zeroValue VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.zeroValue
  simp only [ofFloat]
  have literal : (model rest).literal none .real (0.0 : ℝ)=
      VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.value32 (FP.Value.zero .fp32) := by
    norm_num [model,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.model,
      VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
      VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word,
      VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
      VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
      show FloatDType.real≠.bf16 by decide]
  rw [literal]
  change value16 (FP.cast .bf16 .ieeeValue (FP.Value.zero .fp32))=value16 positiveZero
  exact congrArg value16 (by decide +kernel)

theorem sum16_sixteen_row {n : Nat} (xs : Values Carrier .bf16 [n,16]) (i : Fin n) :
    sum16 (shape := [n,16]) (1 : Fin 2) Bool.false xs (i,PUnit.unit) =
      value16 (FP.cast .bf16 .ieeeValue
        ((List.finRange 16).foldl
          (fun a k => FP.add .ieeeValue a (FP.cast .fp32 .ieeeValue (xs (i,k,PUnit.unit)).1))
          (FP.Value.zero .fp32))) := by rfl

theorem sum16_signed_zeros {n : Nat} (xs : Values Carrier .bf16 [n,16]) (i : Fin n)
    (h : ∀ k : Fin 16, xs (i,k,PUnit.unit)=value16 (if k.val=0 then negativeZero else positiveZero)) :
    sum16 (shape := [n,16]) (1 : Fin 2) Bool.false xs (i,PUnit.unit)=value16 positiveZero := by
  rw [sum16_sixteen_row]
  simp only [h]
  apply congrArg value16
  change FP.cast .bf16 .ieeeValue
    ((List.finRange 16).foldl
      (fun a k => FP.add .ieeeValue a
        (FP.cast .fp32 .ieeeValue (if k.val=0 then negativeZero else positiveZero)))
      (FP.Value.zero .fp32))=positiveZero
  decide +kernel

#axiomsClean triton_rem17
#axiomsClean zeros_distinct
#axiomsClean zero_value
#axiomsClean sum16_sixteen_row
#axiomsClean sum16_signed_zeros
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.Kernels.original

abbrev original0 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0

abbrev original0Execution := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0Execution

abbrev original0_at := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0_at

abbrev original0_at_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0_at_run

abbrev original0_frame_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0_frame_run

abbrev original1 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1

abbrev original1Execution := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1Execution

abbrev original1_at := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1_at

abbrev original1_at_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1_at_run

abbrev original1_frame_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1_frame_run

abbrev original2 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2

abbrev original2Execution := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2Execution

abbrev original2_at := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2_at

abbrev original2_at_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2_at_run

abbrev original2_frame_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2_frame_run

abbrev original3 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3

abbrev original3Execution := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3Execution

abbrev original3_at := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3_at

abbrev original3_at_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3_at_run

abbrev original3_frame_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3_frame_run

def original4 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r4_z = tl.arange($(2176))
    r4_value = tl.where((((r4_z % $(17)) >= $(0)) & ((r4_z % $(17)) < $(16)) & (((r4_z % $(17)) - $(0)) % $(1) == $(0))), tl.load($(input1_ptr) + ((((r4_z / $(17)) % $(128)) * $(16)) + (((r4_z % $(17)) - $(0)) % $(16))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(2176)])
    tl.store($(vslice_backward_ptr) + r4_z, r4_value)
  }

def original4Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original4.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original4Execution

def original5 : ComputeKernel :=
  let vwhere_ptr : RegionName := "vwhere"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vgather_ptr : RegionName := "vgather"
  triton {
    r5_z = tl.arange($(512))
    r5_value = tl.load($(vslice_backward_ptr) + ((((r5_z / $(4)) % $(128)) * $(17)) + (tl.load($(vwhere_ptr) + ((((r5_z / $(4)) % $(128)) * $(4)) + (r5_z % $(4))), dtype=tl.int64) % $(17))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(512)])
    tl.store($(vgather_ptr) + r5_z, r5_value)
  }

def original5Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original5.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original5Execution

def original6 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vgather_ptr : RegionName := "vgather"
  triton {
    z = tl.arange($(512))
    value = tl.load($(vgather_ptr) + ((((z / $(4)) % $(128)) * $(4)) + (z % $(4))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(512)])
    tl.store($(out_ptr) + z, value)
  }

def original6Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original6.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original6Execution

theorem original_stages : originalSource.surfaceBody =
    (original0).surfaceBody ++ ((original1).surfaceBody ++ ((original2).surfaceBody ++ ((original3).surfaceBody ++ ((original4).surfaceBody ++ ((original5).surfaceBody ++ ((original6).surfaceBody)))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.Kernels.candidate

abbrev candidate0 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0

abbrev candidate0Execution := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0Execution

abbrev candidate0_at := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0_at

abbrev candidate0_at_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0_at_run

abbrev candidate0_frame_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0_frame_run

def candidate1 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_veq_ptr : RegionName := "candidate_veq"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r1_z = tl.arange($(8192))
    r1_value = tl.where(tl.load($(candidate_veq_ptr) + ((((r1_z / $(64)) % $(128)) * $(64)) + (((r1_z / $(16)) % $(4)) * $(16)) + (r1_z % $(16))), dtype=tl.int1), tl.load($(input1_ptr) + ((((r1_z / $(64)) % $(128)) * $(16)) + (r1_z % $(16))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(8192)])
    tl.store($(candidate_vwhere_1_ptr) + r1_z, r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate1.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate1Execution

def candidate2 : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  triton {
    r2_z = tl.arange($(512))
    r2_lane = tl.arange($(16))
    r2_value = tl.sum(tl.load($(candidate_vwhere_1_ptr) + ((((r2_z[:, None] / $(4)) % $(128)) * $(64)) + ((r2_z[:, None] % $(4)) * $(16)) + r2_lane[None, :]), dtype=tl.bfloat16), axis=1)
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(candidate_vsum_2_ptr) + r2_z, r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate2.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate2Execution

def candidate3 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  triton {
    z = tl.arange($(512))
    value = tl.load($(candidate_vsum_2_ptr) + ((((z / $(4)) % $(128)) * $(4)) + (z % $(4))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(512)])
    tl.store($(out_ptr) + z, value)
  }

def candidate3Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate3.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate3Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0).surfaceBody ++ ((candidate1).surfaceBody ++ ((candidate2).surfaceBody ++ ((candidate3).surfaceBody))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  s6 : State Carrier
  h0 : run (model rest) original0.surfaceBody initial=some s0
  h1 : run (model rest) original1.surfaceBody s0=some s1
  h2 : run (model rest) original2.surfaceBody s1=some s2
  h3 : run (model rest) original3.surfaceBody s2=some s3
  h4 : run (model rest) original4.surfaceBody s3=some s4
  h5 : run (model rest) original5.surfaceBody s4=some s5
  h6 : run (model rest) original6.surfaceBody s5=some s6

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest initial
  obtain ⟨s1,h1⟩ := original1Execution rest s0
  obtain ⟨s2,h2⟩ := original2Execution rest s1
  obtain ⟨s3,h3⟩ := original3Execution rest s2
  obtain ⟨s4,h4⟩ := original4Execution rest s3
  obtain ⟨s5,h5⟩ := original5Execution rest s4
  obtain ⟨s6,h6⟩ := original6Execution rest s5
  exact ⟨s0,s1,s2,s3,s4,s5,s6,h0,h1,h2,h3,h4,h5,h6⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial=some t.s6 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  exact t.h6
#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) candidate0.surfaceBody initial=some s0
  h1 : run (model rest) candidate1.surfaceBody s0=some s1
  h2 : run (model rest) candidate2.surfaceBody s1=some s2
  h3 : run (model rest) candidate3.surfaceBody s2=some s3

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : CandidateTrace rest initial) :
    run (model rest) candidateSource.surfaceBody initial=some t.s3 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3
#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure PrefixTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) original0.surfaceBody initial=some s0
  h1 : run (model rest) original1.surfaceBody s0=some s1
  h2 : run (model rest) original2.surfaceBody s1=some s2
  h3 : run (model rest) original3.surfaceBody s2=some s3

def prefixOfOriginal (rest : Algebra Carrier) (initial : State Carrier) (o : OriginalTrace rest initial) :
    PrefixTrace rest initial := ⟨o.s0,o.s1,o.s2,o.s3,o.h0,o.h1,o.h2,o.h3⟩

theorem original_prefix_frame (rest : Algebra Carrier) (initial : State Carrier)
    (o : PrefixTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vne") (h1 : q≠"vlt") (h2 : q≠"vbitwise_and") (h3 : q≠"vwhere") :
    o.s3.mem q offset=initial.mem q offset := by
  rw [original3_frame_run rest o.s2 o.s3 o.h3 q offset (Or.inl h3),
    original2_frame_run rest o.s1 o.s2 o.h2 q offset (Or.inl h2),
    original1_frame_run rest o.s0 o.s1 o.h1 q offset (Or.inl h1),
    original0_frame_run rest initial o.s0 o.h0 q offset (Or.inl h0)]

theorem original_mask_true (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (o : PrefixTrace rest initial) (i : Fin 512) :
    o.s2.mem "vbitwise_and" i.val=Cell.mk .bool Bool.true := by
  rw [original2_at_run rest o.s1 o.s2 o.h2 i]
  simp only [index_eq 128 4 (by decide) i]
  rw [original1_frame_run rest o.s0 o.s1 o.h1 "vne" i.val (Or.inl (by decide)),
    original0_at_run rest initial o.s0 o.h0 i,
    original1_at_run rest o.s0 o.s1 o.h1 i]
  simp only [Cell.read_same,index_eq 128 4 (by decide) i]
  rw [original0_frame_run rest initial o.s0 o.h0 "input0" i.val (Or.inl (by decide))]
  simp [data0]

theorem original_where_zero (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (o : PrefixTrace rest initial) (i : Fin 512) :
    o.s3.mem "vwhere" i.val=Cell.mk .int 0 := by
  rw [original3_at_run rest o.s2 o.s3 o.h3 i]
  simp only [index_eq 128 4 (by decide) i]
  rw [original_mask_true rest initial data0 o i]
  simp only [Cell.read_same,ite_true]
  rw [original2_frame_run rest o.s1 o.s2 o.h2 "input0" i.val (Or.inl (by decide)),
    original1_frame_run rest o.s0 o.s1 o.h1 "input0" i.val (Or.inl (by decide)),
    original0_frame_run rest initial o.s0 o.h0 "input0" i.val (Or.inl (by decide)),data0]

#axiomsClean original_prefix_frame

#axiomsClean original_mask_true

#axiomsClean original_where_zero

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original4_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2176) :
    (original4Execution rest initial).val.mem "vslice_backward" i.val=Cell.mk .bf16 (if i.val%17<16 then (Cell.read .bf16 (initial.mem "input1" (i.val/17%128*16+(i.val%17)%16))) else zeroValue rest) := by
  simp only [original4Execution]
  rw [dense_at 2176 "vslice_backward" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,
    Nat.zero_le,Nat.sub_zero,Nat.mod_one,and_true,true_and,decide_true,Bool.true_and,Bool.and_true]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean original4_at

theorem original4_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original4.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward" ∨ 2176≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original4Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest initial).property)
  rw [same]
  simp only [original4Execution]
  exact dense_frame 2176 "vslice_backward" _ _ q offset outside
#axiomsClean original4_frame_run

theorem original5_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (original5Execution rest initial).val.mem "vgather" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vslice_backward" (Int.toNat (((i.val/4%128*17 : Nat) : Int)+Int.tmod (Cell.read .int (initial.mem "vwhere" (index 128 4 i.val))) 17))))) := by
  simp only [original5Execution]
  rw [dense_at 512 "vgather" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,
    Nat.zero_le,Nat.sub_zero,Nat.mod_one,and_true,true_and,decide_true,Bool.true_and,Bool.and_true]
  try simp only [decide_eq_true_eq]
  simp only [triton_rem17,Int.natCast_mul,Int.natCast_ediv,Int.natCast_emod]
  rfl
#axiomsClean original5_at

theorem original5_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original5.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vgather" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original5Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame 512 "vgather" _ _ q offset outside
#axiomsClean original5_frame_run

theorem original6_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (original6Execution rest initial).val.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vgather" (index 128 4 i.val)))) := by
  simp only [original6Execution]
  rw [dense_at 512 "out" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,
    Nat.zero_le,Nat.sub_zero,Nat.mod_one,and_true,true_and,decide_true,Bool.true_and,Bool.and_true]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean original6_at

theorem original6_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original6.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original6Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest initial).property)
  rw [same]
  simp only [original6Execution]
  exact dense_frame 512 "out" _ _ q offset outside
#axiomsClean original6_frame_run

theorem candidate1_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 8192) :
    (candidate1Execution rest initial).val.mem "candidate_vwhere_1" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "candidate_veq" (i.val/64%128*64+i.val/16%4*16+i.val%16))) then (Cell.read .bf16 (initial.mem "input1" (i.val/64%128*16+i.val%16))) else zeroValue rest) := by
  simp only [candidate1Execution]
  rw [dense_at 8192 "candidate_vwhere_1" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,
    Nat.zero_le,Nat.sub_zero,Nat.mod_one,and_true,true_and,decide_true,Bool.true_and,Bool.and_true]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean candidate1_at

theorem candidate1_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate1.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vwhere_1" ∨ 8192≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest initial).property)
  rw [same]
  simp only [candidate1Execution]
  rw [dense_frame 8192 "candidate_vwhere_1" _ _ q offset outside]
#axiomsClean candidate1_frame_run

theorem candidate2_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (candidate2Execution rest initial).val.mem "candidate_vsum_2" i.val=Cell.mk .bf16 (sum16 (shape := [512,16]) (1 : Fin 2) Bool.false (fun j => (Cell.read .bf16 (initial.mem "candidate_vwhere_1" (j.1.val/4%128*64+j.1.val%4*16+j.2.1.val)))) (i,PUnit.unit)) := by
  simp only [candidate2Execution]
  rw [dense_at 512 "candidate_vsum_2" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,
    Nat.zero_le,Nat.sub_zero,Nat.mod_one,and_true,true_and,decide_true,Bool.true_and,Bool.and_true]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean candidate2_at

theorem candidate2_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate2.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsum_2" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact dense_frame 512 "candidate_vsum_2" _ _ q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (candidate3Execution rest initial).val.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vsum_2" (index 128 4 i.val)))) := by
  simp only [candidate3Execution]
  rw [dense_at 512 "out" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,
    Nat.zero_le,Nat.sub_zero,Nat.mod_one,and_true,true_and,decide_true,Bool.true_and,Bool.and_true]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean candidate3_at

theorem candidate3_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate3.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame 512 "out" _ _ q offset outside
#axiomsClean candidate3_frame_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original4_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original4.surfaceBody initial=some final) (i : Fin 2176) :
    final.mem "vslice_backward" i.val=Cell.mk .bf16 (if i.val%17<16 then (Cell.read .bf16 (initial.mem "input1" (i.val/17%128*16+(i.val%17)%16))) else zeroValue rest) := by
  have same : final=(original4Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest initial).property)
  rw [same]
  exact original4_at rest initial i
#axiomsClean original4_at_run

theorem original5_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original5.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "vgather" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vslice_backward" (Int.toNat (((i.val/4%128*17 : Nat) : Int)+Int.tmod (Cell.read .int (initial.mem "vwhere" (index 128 4 i.val))) 17))))) := by
  have same : final=(original5Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest initial).property)
  rw [same]
  exact original5_at rest initial i
#axiomsClean original5_at_run

theorem original6_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original6.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vgather" (index 128 4 i.val)))) := by
  have same : final=(original6Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest initial).property)
  rw [same]
  exact original6_at rest initial i
#axiomsClean original6_at_run

theorem candidate1_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate1.surfaceBody initial=some final) (i : Fin 8192) :
    final.mem "candidate_vwhere_1" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "candidate_veq" (i.val/64%128*64+i.val/16%4*16+i.val%16))) then (Cell.read .bf16 (initial.mem "input1" (i.val/64%128*16+i.val%16))) else zeroValue rest) := by
  have same : final=(candidate1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest initial).property)
  rw [same]
  exact candidate1_at rest initial i
#axiomsClean candidate1_at_run

theorem candidate2_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate2.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "candidate_vsum_2" i.val=Cell.mk .bf16 (sum16 (shape := [512,16]) (1 : Fin 2) Bool.false (fun j => (Cell.read .bf16 (initial.mem "candidate_vwhere_1" (j.1.val/4%128*64+j.1.val%4*16+j.2.1.val)))) (i,PUnit.unit)) := by
  have same : final=(candidate2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest initial).property)
  rw [same]
  exact candidate2_at rest initial i
#axiomsClean candidate2_at_run

theorem candidate3_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate3.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vsum_2" (index 128 4 i.val)))) := by
  have same : final=(candidate3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest initial).property)
  rw [same]
  exact candidate3_at rest initial i
#axiomsClean candidate3_at_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original_slice_zero (rest : Algebra Carrier) (initial : State Carrier)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 negativeZero)
    (o : OriginalTrace rest initial) : o.s4.mem "vslice_backward" 0=Cell.mk .bf16 (value16 negativeZero) := by
  have cell := original4_at_run rest o.s3 o.s4 o.h4 (0 : Fin 2176)
  simp only [Fin.val_zero,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,
    show (0 : Nat)<16 by decide,ite_true] at cell
  have framed := original_prefix_frame rest initial (prefixOfOriginal rest initial o) "input1" 0
    (by decide) (by decide) (by decide) (by decide)
  simp only [prefixOfOriginal] at framed
  rw [framed,data1] at cell
  exact cell

theorem original_gather_zero (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 negativeZero)
    (o : OriginalTrace rest initial) : o.s5.mem "vgather" 0=Cell.mk .bf16 (value16 negativeZero) := by
  have cell := original5_at_run rest o.s4 o.s5 o.h5 (0 : Fin 512)
  simp only [Fin.val_zero,index,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] at cell
  have whereZero := original_where_zero rest initial data0 (prefixOfOriginal rest initial o) (0 : Fin 512)
  simp only [prefixOfOriginal,Fin.val_zero] at whereZero
  rw [original4_frame_run rest o.s3 o.s4 o.h4 "vwhere" 0 (Or.inl (by decide)),whereZero] at cell
  simp only [Cell.read_same,Int.zero_tmod,Int.natCast_zero,Int.zero_add,Int.toNat_zero] at cell
  rw [original_slice_zero rest initial data1 o] at cell
  simpa only [Cell.read_same] using cell

theorem original_output (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 negativeZero)
    (o : OriginalTrace rest initial) : o.s6.mem "out" 0=Cell.mk .bf16 (value16 negativeZero) := by
  have cell := original6_at_run rest o.s5 o.s6 o.h6 (0 : Fin 512)
  simp only [Fin.val_zero,index,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] at cell
  rw [original_gather_zero rest initial data0 data1 o] at cell
  simpa only [Cell.read_same] using cell

theorem candidate_selected (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 negativeZero)
    (c : CandidateTrace rest initial) (i : Fin 8192) :
    c.s1.mem "candidate_vwhere_1" i.val=
      Cell.mk .bf16 (value16 (if i.val%16=0 then negativeZero else positiveZero)) := by
  rw [candidate1_at_run rest c.s0 c.s1 c.h1 i,
    VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.three_index i,
    candidate0_at_run rest initial c.s0 c.h0 i]
  simp only [Cell.read_same,data0]
  rw [candidate0_frame_run rest initial c.s0 c.h0 "input1" _ (Or.inl (by decide)),data1,zero_value]
  by_cases col0 : i.val%16=0
  · simp [col0]
  · have cast_ne : ((i.val%16 : Nat) : Int)≠0 := by exact_mod_cast col0
    have not_dvd : ¬(16 : Int)∣(i.val : Int) := by
      intro divided
      have zero : ((i.val%16 : Nat) : Int)=0 := by
        simpa only [Int.natCast_emod] using Int.emod_eq_zero_of_dvd divided
      exact cast_ne zero
    simp [col0,not_dvd,eq_comm]

theorem candidate_sum_zero (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 negativeZero)
    (c : CandidateTrace rest initial) : c.s2.mem "candidate_vsum_2" 0=Cell.mk .bf16 (value16 positiveZero) := by
  have cell := candidate2_at_run rest c.s1 c.s2 c.h2 (0 : Fin 512)
  simp only [Fin.val_zero] at cell
  rw [cell]
  apply congrArg (Cell.mk .bf16)
  refine sum16_signed_zeros _ (0 : Fin 512) ?_
  intro k
  simp only [Fin.val_zero,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  change Cell.read .bf16 (c.s1.mem "candidate_vwhere_1" k.val)=_
  rw [candidate_selected rest initial data0 data1 c ⟨k.val,k.isLt.trans (by decide : 16<8192)⟩]
  simp only [Cell.read_same,Nat.mod_eq_of_lt k.isLt]

theorem candidate_output (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 negativeZero)
    (c : CandidateTrace rest initial) : c.s3.mem "out" 0=Cell.mk .bf16 (value16 positiveZero) := by
  have cell := candidate3_at_run rest c.s2 c.s3 c.h3 (0 : Fin 512)
  simp only [Fin.val_zero,index,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] at cell
  rw [candidate_sum_zero rest initial data0 data1 c] at cell
  simpa only [Cell.read_same] using cell

#axiomsClean original_slice_zero
#axiomsClean original_gather_zero
#axiomsClean original_output
#axiomsClean candidate_selected
#axiomsClean candidate_sum_zero
#axiomsClean candidate_output
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.admissible α

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => (0 : Int)
  · exact fun _ => value16 negativeZero

def witnessState : State Carrier where
  mem := fun region _ => if region="input0" then Cell.mk .int 0 else Cell.mk .bf16 (value16 negativeZero)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat :=
  if region ∈ (io Carrier).buffers then 8192 else 0

theorem witness_admissible : admissible witnessVals := by trivial

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "input0" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j < witnessBounds "input1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<2048 := j.1.isLt
      have capacity : 2048≤witnessBounds "input1" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
  · intro o j active
    fin_cases o
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "out"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "out" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
  · intro k j active
    fin_cases k
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vne"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vne" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vlt"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vlt" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vbitwise_and"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vbitwise_and" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vwhere"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vwhere" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [2176] at j
      change TileShape.linearIndex [2176] j < witnessBounds "vslice_backward"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<2176 := j.1.isLt
      have capacity : 2176≤witnessBounds "vslice_backward" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vgather"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vgather" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j < witnessBounds "candidate_veq"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<8192 := j.1.isLt
      have capacity : 8192≤witnessBounds "candidate_veq" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j < witnessBounds "candidate_vwhere_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<8192 := j.1.isLt
      have capacity : 8192≤witnessBounds "candidate_vwhere_1" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "candidate_vsum_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "candidate_vsum_2" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core]
      exact bound.trans_le capacity

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i <;> rfl

theorem output_distinct : Cell.mk .bf16 (value16 negativeZero)≠Cell.mk .bf16 (value16 positiveZero) := by
  intro same
  have words := congrArg (fun c : Cell Carrier => Cell.read .bf16 c) same
  simp only [Cell.read_same] at words
  exact zeros_distinct words

#axiomsClean witness_admissible
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean output_distinct
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem gather_address_bound (rowValue x : Int) (hrow : rowValue<128) :
    (rowValue*17+Int.tmod x 17).toNat<8192 := by
  have hrem := Int.tmod_lt_of_pos x (by decide : (0 : Int)<17)
  omega

#axiomsClean gather_address_bound
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def Capacity (bounds : RegionName → Nat) : Prop :=
  ∀ q ∈ (io Carrier).buffers,8192≤bounds q

theorem witness_capacity : Capacity witnessBounds := by
  intro q mem
  simp only [witnessBounds,if_pos mem,le_refl]

theorem original0_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original0.surfaceBody initial := by
  have h0 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h1 : 8192≤bounds "vne" := wide "vne" (by decide)
  simp [original0,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean original0_safe

theorem original1_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original1.surfaceBody initial := by
  have h0 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h1 : 8192≤bounds "vlt" := wide "vlt" (by decide)
  simp [original1,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean original1_safe

theorem original2_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original2.surfaceBody initial := by
  have h0 : 8192≤bounds "vne" := wide "vne" (by decide)
  have h1 : 8192≤bounds "vlt" := wide "vlt" (by decide)
  have h2 : 8192≤bounds "vbitwise_and" := wide "vbitwise_and" (by decide)
  simp [original2,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h1)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h2)
#axiomsClean original2_safe

theorem original3_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original3.surfaceBody initial := by
  have h0 : 8192≤bounds "vbitwise_and" := wide "vbitwise_and" (by decide)
  have h1 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h2 : 8192≤bounds "vwhere" := wide "vwhere" (by decide)
  simp [original3,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h1)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h2)
#axiomsClean original3_safe

theorem original4_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original4.surfaceBody initial := by
  have h0 : 8192≤bounds "input1" := wide "input1" (by decide)
  have h1 : 8192≤bounds "vslice_backward" := wide "vslice_backward" (by decide)
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/17) (i.val%17) (by decide) (by decide)).trans_le ((by decide : 2048≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 2176≤8192).trans h1)
#axiomsClean original4_safe

theorem original5_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original5.surfaceBody initial := by
  have h0 : 8192≤bounds "vslice_backward" := wide "vslice_backward" (by decide)
  have h1 : 8192≤bounds "vwhere" := wide "vwhere" (by decide)
  have h2 : 8192≤bounds "vgather" := wide "vgather" (by decide)
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h1)
  · intro i
    simp only [triton_rem17]
    apply Nat.lt_of_lt_of_le ?_ h0
    apply gather_address_bound
    exact Int.emod_lt_of_pos _ (by decide : (0 : Int)<128)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h2)
#axiomsClean original5_safe

theorem original6_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original6.surfaceBody initial := by
  have h0 : 8192≤bounds "vgather" := wide "vgather" (by decide)
  have h1 : 8192≤bounds "out" := wide "out" (by decide)
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean original6_safe

theorem candidate0_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate0.surfaceBody initial := by
  have h0 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h1 : 8192≤bounds "candidate_veq" := wide "candidate_veq" (by decide)
  simp [candidate0,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/64) (i.val/16) (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 8192≤8192).trans h1)
#axiomsClean candidate0_safe

theorem candidate1_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate1.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_veq" := wide "candidate_veq" (by decide)
  have h1 : 8192≤bounds "input1" := wide "input1" (by decide)
  have h2 : 8192≤bounds "candidate_vwhere_1" := wide "candidate_vwhere_1" (by decide)
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have sub := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 4 16 (i.val/16) i.val (by decide) (by decide)
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 64 (i.val/64) (i.val/16%4*16+i.val%16) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt sub] at whole
    simpa only [Nat.add_assoc] using whole.trans_le ((by decide : 8192≤8192).trans h0)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/64) i.val (by decide) (by decide)).trans_le ((by decide : 2048≤8192).trans h1)
  · intro i
    exact i.isLt.trans_le ((by decide : 8192≤8192).trans h2)
#axiomsClean candidate1_safe

theorem candidate2_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate2.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_vwhere_1" := wide "candidate_vwhere_1" (by decide)
  have h1 : 8192≤bounds "candidate_vsum_2" := wide "candidate_vsum_2" (by decide)
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  simp [Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Region.cast]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have sub := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 4 16 i.val k.val (by decide) (by decide)
    rw [Nat.mod_eq_of_lt k.isLt] at sub
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 64 (i.val/4) (i.val%4*16+k.val) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt sub] at whole
    simpa only [Nat.add_assoc] using whole.trans_le ((by decide : 8192≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean candidate2_safe

theorem candidate3_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate3.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_vsum_2" := wide "candidate_vsum_2" (by decide)
  have h1 : 8192≤bounds "out" := wide "out" (by decide)
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean candidate3_safe

theorem original_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) (t : OriginalTrace rest initial) :
    Safety.traceSafeList (model rest) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest bounds wide initial,?_⟩
  intro z0 hz0
  have same0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest bounds wide t.s0,?_⟩
  intro z1 hz1
  have same1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest bounds wide t.s1,?_⟩
  intro z2 hz2
  have same2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe rest bounds wide t.s2,?_⟩
  intro z3 hz3
  have same3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe rest bounds wide t.s3,?_⟩
  intro z4 hz4
  have same4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨original5_safe rest bounds wide t.s4,?_⟩
  intro z5 hz5
  have same5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  exact original6_safe rest bounds wide t.s5
#axiomsClean original_trace_safe

theorem candidate_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) (t : CandidateTrace rest initial) :
    Safety.traceSafeList (model rest) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest bounds wide initial,?_⟩
  intro z0 hz0
  have same0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest bounds wide t.s0,?_⟩
  intro z1 hz1
  have same1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest bounds wide t.s1,?_⟩
  intro z2 hz2
  have same2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact candidate3_safe rest bounds wide t.s2
#axiomsClean candidate_trace_safe

#axiomsClean witness_capacity
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_trace_safe rest witnessBounds witness_capacity _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds witness_capacity _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState=some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState=some right ∧
    left.mem "out" 0=Cell.mk .bf16 (value16 negativeZero) ∧ right.mem "out" 0=Cell.mk .bf16 (value16 positiveZero) := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  have data0 : ∀ k, Cell.read .int (seed.mem "input0" k)=0 := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have data1 : ∀ k, Cell.read .bf16 (seed.mem "input1" k)=value16 negativeZero := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left.s6,right.s3,?_,?_,original_output rest seed data0 data1 left,
    candidate_output rest seed data0 data1 right⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run rest seed left
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run rest seed right

#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
open scoped VeriTile.Spec

/-- Every selected Int index is zero and every BF16 input gradient is
negative zero. The original padded gather preserves its word, while the
candidate sixteen-lane typed sum accumulates from FP32 positive zero and
narrows to BF16 positive zero. Both complete unchanged sources execute safely
under the original public input conditions and canonical typed IO. This strict
word software-model witness adds no numerical admission or native backend
claim. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨0,by decide⟩ : Fin 512),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_dprobs.SourceGraph

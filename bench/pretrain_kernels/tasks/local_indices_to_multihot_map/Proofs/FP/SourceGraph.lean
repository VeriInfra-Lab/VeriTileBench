import bench.pretrain_kernels.tasks.local_indices_to_multihot_probs.Proofs.FP.SourceGraph
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_indices_to_multihot_map.Kernels
import bench.pretrain_kernels.tasks.local_indices_to_multihot_map.IO
import VeriTile.Triton.Float.StructuralSafetyLoops
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.Carrier
abbrev model := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.model
abbrev index := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index
abbrev index_eq := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.index_eq
abbrev cast_same := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.cast_same
abbrev three_index := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.three_index

def sanitize (x : Int) : Int := if x≠(-1) ∧ x<16 then x else 16

theorem sanitize_match (x : Int) (j : Fin 16) :
    sanitize x=(j.val : Int) ↔ x=(j.val : Int) := by
  have nonneg : (0 : Int)≤j.val := by exact_mod_cast Nat.zero_le j.val
  have upper : (j.val : Int)<16 := by exact_mod_cast j.isLt
  unfold sanitize
  by_cases hx : x=(j.val : Int)
  · subst x
    have ne : (j.val : Int)≠(-1) := by omega
    simp [ne,upper]
  · split_ifs <;> omega

/-- Four uint32 Boolean counts cannot overflow their 2^32 accumulator. -/
theorem count4_positive (a b c d : Bool) :
    (0<(((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)+(if d then 1 else 0)) : Nat)%4294967296) ↔
      (a = Bool.true ∨ b = Bool.true ∨ c = Bool.true ∨ d = Bool.true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#axiomsClean sanitize_match
#axiomsClean count4_positive
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph (sum_supported)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.Kernels.original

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
  let vwhere_ptr : RegionName := "vwhere"
  let vscatter_ptr : RegionName := "vscatter"
  triton {
    r4_z = tl.arange($(2176))
    r4_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(2176)])
    for r4_lane in range($(4)) {
      r4_value = tl.where(tl.load($(vwhere_ptr) + ((((r4_z / $(17)) % $(128)) * $(4)) + (r4_lane % $(4))), dtype=tl.int64) == tl.cast((r4_z % $(17)), tl.int64), tl.full([], $(1), dtype=tl.int64), r4_value)
    }
    r4_value = tl.broadcast_to(r4_value, [$(2176)])
    tl.store($(vscatter_ptr) + r4_z, r4_value)
  }

def original5 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r5_z = tl.arange($(2048))
    r5_value = (tl.load($(vscatter_ptr) + ((((r5_z / $(16)) % $(128)) * $(17)) + (r5_z % $(16))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(2048)])
    tl.store($(vto_copy_1_ptr) + r5_z, r5_value)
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
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r6_z = tl.arange($(2048))
    r6_value = tl.where(tl.load($(vto_copy_1_ptr) + ((((r6_z / $(16)) % $(128)) * $(16)) + (r6_z % $(16))), dtype=tl.int1), tl.cast(1.0, tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(2048)])
    tl.store($(vto_copy_2_ptr) + r6_z, r6_value)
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

def original7 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    z = tl.arange($(2048))
    value = tl.load($(vto_copy_2_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

def original7Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original7.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original7Execution

theorem original_stages : originalSource.surfaceBody =
    (original0).surfaceBody ++ ((original1).surfaceBody ++ ((original2).surfaceBody ++ ((original3).surfaceBody ++ ((original4).surfaceBody ++ ((original5).surfaceBody ++ ((original6).surfaceBody ++ ((original7).surfaceBody))))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.Kernels.candidate

abbrev candidate0 := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0

abbrev candidate0Execution := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0Execution

abbrev candidate0_at := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0_at

abbrev candidate0_at_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0_at_run

abbrev candidate0_frame_run := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0_frame_run

def candidate1 : ComputeKernel :=
  let candidate_veq_ptr : RegionName := "candidate_veq"
  let candidate_vany_1_ptr : RegionName := "candidate_vany_1"
  triton {
    r1_z = tl.arange($(2048))
    r1_lane = tl.arange($(4))
    r1_value = tl.sum(tl.load($(candidate_veq_ptr) + ((((r1_z[:, None] / $(16)) % $(128)) * $(64)) + ((r1_lane[None, :] % $(4)) * $(16)) + (r1_z[:, None] % $(16))), dtype=tl.int1), axis=1) > $(0)
    r1_value = tl.broadcast_to(r1_value, [$(2048)])
    tl.store($(candidate_vany_1_ptr) + r1_z, r1_value)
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
  let candidate_vany_1_ptr : RegionName := "candidate_vany_1"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r2_z = tl.arange($(2048))
    r2_value = tl.where(tl.load($(candidate_vany_1_ptr) + ((((r2_z / $(16)) % $(128)) * $(16)) + (r2_z % $(16))), dtype=tl.int1), tl.cast(1.0, tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(2048)])
    tl.store($(candidate_vto_copy_ptr) + r2_z, r2_value)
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
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    z = tl.arange($(2048))
    value = tl.load($(candidate_vto_copy_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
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
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def scatterPrefix := original4.surfaceBody.take 2
def scatterBody :=
  match original4.surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []
def scatterSuffix := original4.surfaceBody.drop 3

theorem scatter_code : original4.surfaceBody=scatterPrefix ++
    ([.forRangeDyn "r4_lane" (.constNat 0) (.constNat 4) (.constNat 1) scatterBody] ++ scatterSuffix) := by rfl

structure Headers (s : State Carrier) where
  z : s.regs .nat [2176] "r4_z"=some (fun i => i.1.val)
  value : Values Carrier .int [2176]
  val : s.regs .int [2176] "r4_value"=some value

def prefixExecution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) scatterPrefix initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterPrefix,original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind]
  rfl

def prefix_headers (rest : Algebra Carrier) (initial : State Carrier) :
    Headers (prefixExecution rest initial).val where
  z := by simp [prefixExecution,State.setReg]
  value := ((prefixExecution rest initial).val.regs .int [2176] "r4_value").getD (fun _ => default)
  val := by simp [prefixExecution,State.setReg]

def bodyExecution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (h : Headers initial)
    (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n)) :
    {final : State Carrier // run (model rest) scatterBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterBody,original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,hn,State.setReg,numeric,integralMod,integralFloorDiv,numericEq,numericLt,numericLe,natLt,natLe,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop]
  rfl

def body_headers (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (h : Headers initial)
    (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n)) :
    Headers (bodyExecution rest n initial h hn).val where
  z := by simp [bodyExecution,State.setReg,h.z]
  value := ((bodyExecution rest n initial h hn).val.regs .int [2176] "r4_value").getD (fun _ => default)
  val := by simp [bodyExecution,State.setReg]

def body_headers_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (h : Headers initial) (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n))
    (executed : run (model rest) scatterBody initial=some final) : Headers final := by
  have same : final=(bodyExecution rest n initial h hn).val :=
    Option.some.inj (executed.symm.trans (bodyExecution rest n initial h hn).property)
  subst final
  exact body_headers rest n initial h hn

def lane_headers (initial : State Carrier) (h : Headers initial) (n : Nat) :
    Headers (initial.setReg "r4_lane" .nat [] (fun _ => n)) where
  z := by simp [State.setReg,h.z]
  value := h.value
  val := by simp [State.setReg,h.val]

theorem lane_reg (initial : State Carrier) (n : Nat) :
    (initial.setReg "r4_lane" .nat [] (fun _ => n)).regs .nat [] "r4_lane"=some (fun _ => n) := by
  simp [State.setReg]

def suffixExecution (rest : Algebra Carrier) (initial : State Carrier) (h : Headers initial) :
    {final : State Carrier // run (model rest) scatterSuffix initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterSuffix,original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,State.setReg,numeric,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,bop,store,State.scatter_regs]
  rfl

#axiomsClean scatter_code
#axiomsClean prefixExecution
#axiomsClean prefix_headers
#axiomsClean bodyExecution
#axiomsClean body_headers
#axiomsClean body_headers_run
#axiomsClean lane_headers
#axiomsClean lane_reg
#axiomsClean suffixExecution
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def prefix_headers_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) scatterPrefix initial=some final) : Headers final := by
  have same : final=(prefixExecution rest initial).val :=
    Option.some.inj (executed.symm.trans (prefixExecution rest initial).property)
  subst final
  exact prefix_headers rest initial

structure ScatterTrace (rest : Algebra Carrier) (initial : State Carrier) where
  p : State Carrier
  hp : run (model rest) scatterPrefix initial=some p
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) scatterBody (p.setReg "r4_lane" .nat [] (fun _ => 0))=some s0
  h1 : run (model rest) scatterBody (s0.setReg "r4_lane" .nat [] (fun _ => 1))=some s1
  h2 : run (model rest) scatterBody (s1.setReg "r4_lane" .nat [] (fun _ => 2))=some s2
  h3 : run (model rest) scatterBody (s2.setReg "r4_lane" .nat [] (fun _ => 3))=some s3

def scatterTrace (rest : Algebra Carrier) (initial : State Carrier) : ScatterTrace rest initial := by
  obtain ⟨p,hp⟩ := prefixExecution rest initial
  have hi : Headers p := prefix_headers_run rest initial p hp
  let a0 := p.setReg "r4_lane" .nat [] (fun _ => 0)
  have ia0 : Headers a0 := lane_headers p hi 0
  have la0 : a0.regs .nat [] "r4_lane"=some (fun _ => 0) := lane_reg p 0
  obtain ⟨s0,h0⟩ := bodyExecution rest 0 a0 ia0 la0
  have hi0 := body_headers_run rest 0 a0 s0 ia0 la0 h0
  let a1 := s0.setReg "r4_lane" .nat [] (fun _ => 1)
  have ia1 : Headers a1 := lane_headers s0 hi0 1
  have la1 : a1.regs .nat [] "r4_lane"=some (fun _ => 1) := lane_reg s0 1
  obtain ⟨s1,h1⟩ := bodyExecution rest 1 a1 ia1 la1
  have hi1 := body_headers_run rest 1 a1 s1 ia1 la1 h1
  let a2 := s1.setReg "r4_lane" .nat [] (fun _ => 2)
  have ia2 : Headers a2 := lane_headers s1 hi1 2
  have la2 : a2.regs .nat [] "r4_lane"=some (fun _ => 2) := lane_reg s1 2
  obtain ⟨s2,h2⟩ := bodyExecution rest 2 a2 ia2 la2
  have hi2 := body_headers_run rest 2 a2 s2 ia2 la2 h2
  let a3 := s2.setReg "r4_lane" .nat [] (fun _ => 3)
  have ia3 : Headers a3 := lane_headers s2 hi2 3
  have la3 : a3.regs .nat [] "r4_lane"=some (fun _ => 3) := lane_reg s2 3
  obtain ⟨s3,h3⟩ := bodyExecution rest 3 a3 ia3 la3
  have hi3 := body_headers_run rest 3 a3 s3 ia3 la3 h3
  exact ⟨p,hp,s0,s1,s2,s3,h0,h1,h2,h3⟩

def scatter_trace_headers (rest : Algebra Carrier) (initial : State Carrier)
    (t : ScatterTrace rest initial) : Headers t.s3 := by
  have hi : Headers t.p := prefix_headers_run rest initial t.p t.hp
  have hi0 := body_headers_run rest 0 (t.p.setReg "r4_lane" .nat [] (fun _ => 0)) t.s0 (lane_headers t.p hi 0) (lane_reg t.p 0) t.h0
  have hi1 := body_headers_run rest 1 (t.s0.setReg "r4_lane" .nat [] (fun _ => 1)) t.s1 (lane_headers t.s0 hi0 1) (lane_reg t.s0 1) t.h1
  have hi2 := body_headers_run rest 2 (t.s1.setReg "r4_lane" .nat [] (fun _ => 2)) t.s2 (lane_headers t.s1 hi1 2) (lane_reg t.s1 2) t.h2
  have hi3 := body_headers_run rest 3 (t.s2.setReg "r4_lane" .nat [] (fun _ => 3)) t.s3 (lane_headers t.s2 hi2 3) (lane_reg t.s2 3) t.h3
  exact hi3

theorem scatter_range_run (rest : Algebra Carrier) (initial : State Carrier) (t : ScatterTrace rest initial) :
    run (model rest) (scatterPrefix ++ [.forRangeDyn "r4_lane" (.constNat 0) (.constNat 4) (.constNat 1) scatterBody]) initial=some t.s3 := by
  rw [run_append,t.hp]
  simp only [Option.bind_some]
  suffices hrange : range (model rest) "r4_lane" 0 4 1 scatterBody t.p=some t.s3 by
    simpa only [run,step,evalOp_unfold,Bind.bind,Option.bind,hrange]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h0]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0+1 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h1]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0+1+1 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h2]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0+1+1+1 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h3]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp

def original4Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original4.surfaceBody initial=some final} := by
  let t := scatterTrace rest initial
  obtain ⟨final,executed⟩ := suffixExecution rest t.s3 (scatter_trace_headers rest initial t)
  refine ⟨final,?_⟩
  rw [scatter_code,←List.append_assoc,run_append,scatter_range_run rest initial t]
  simp only [Option.bind_some]
  exact executed

#axiomsClean prefix_headers_run
#axiomsClean scatterTrace
#axiomsClean scatter_trace_headers
#axiomsClean scatter_range_run
#axiomsClean original4Execution
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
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
  s7 : State Carrier
  h0 : run (model rest) original0.surfaceBody initial=some s0
  h1 : run (model rest) original1.surfaceBody s0=some s1
  h2 : run (model rest) original2.surfaceBody s1=some s2
  h3 : run (model rest) original3.surfaceBody s2=some s3
  h4 : run (model rest) original4.surfaceBody s3=some s4
  h5 : run (model rest) original5.surfaceBody s4=some s5
  h6 : run (model rest) original6.surfaceBody s5=some s6
  h7 : run (model rest) original7.surfaceBody s6=some s7

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest initial
  obtain ⟨s1,h1⟩ := original1Execution rest s0
  obtain ⟨s2,h2⟩ := original2Execution rest s1
  obtain ⟨s3,h3⟩ := original3Execution rest s2
  obtain ⟨s4,h4⟩ := original4Execution rest s3
  obtain ⟨s5,h5⟩ := original5Execution rest s4
  obtain ⟨s6,h6⟩ := original6Execution rest s5
  obtain ⟨s7,h7⟩ := original7Execution rest s6
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial=some t.s7 := by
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
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  exact t.h7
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
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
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

theorem original_mask (rest : Algebra Carrier) (initial : State Carrier)
    (o : PrefixTrace rest initial) (i : Fin 512) :
    o.s2.mem "vbitwise_and" i.val=Cell.mk .bool
      (decide (Cell.read .int (initial.mem "input0" i.val)≠(-1) ∧
               Cell.read .int (initial.mem "input0" i.val)<16)) := by
  rw [original2_at_run rest o.s1 o.s2 o.h2 i]
  simp only [index_eq 128 4 (by decide) i]
  rw [original1_frame_run rest o.s0 o.s1 o.h1 "vne" i.val (Or.inl (by decide)),
    original0_at_run rest initial o.s0 o.h0 i,
    original1_at_run rest o.s0 o.s1 o.h1 i]
  simp only [Cell.read_same,index_eq 128 4 (by decide) i]
  rw [original0_frame_run rest initial o.s0 o.h0 "input0" i.val (Or.inl (by decide))]
  simp

theorem original_sanitized (rest : Algebra Carrier) (initial : State Carrier)
    (o : PrefixTrace rest initial) (i : Fin 512) :
    o.s3.mem "vwhere" i.val=Cell.mk .int (sanitize (Cell.read .int (initial.mem "input0" i.val))) := by
  rw [original3_at_run rest o.s2 o.s3 o.h3 i]
  simp only [index_eq 128 4 (by decide) i]
  rw [original_mask rest initial o i]
  simp only [Cell.read_same,decide_eq_true_eq]
  rw [original2_frame_run rest o.s1 o.s2 o.h2 "input0" i.val (Or.inl (by decide)),
    original1_frame_run rest o.s0 o.s1 o.h1 "input0" i.val (Or.inl (by decide)),
    original0_frame_run rest initial o.s0 o.h0 "input0" i.val (Or.inl (by decide))]
  rfl
#axiomsClean original_prefix_frame
#axiomsClean original_mask
#axiomsClean original_sanitized

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def flag (initial : State Carrier) (i : Fin 2048) (k : Fin 4) : Bool :=
  Cell.read .bool (initial.mem "candidate_veq" (i.val/16%128*64+k.val%4*16+i.val%16))
def rowCount (initial : State Carrier) (i : Fin 2048) : Nat :=
  TileShape.discreteBoolSum (shape := [2048,4]) (1 : Fin 2) Bool.false
    (fun j => Cell.read .bool (initial.mem "candidate_veq"
      (j.1.val/16%128*64+j.2.1.val%4*16+j.1.val%16))) (i,PUnit.unit)
def zeroValue (rest : Algebra Carrier) :=
  (model rest).cast none .real .bf16 ((model rest).literal none .real 0.0)
def oneValue (rest : Algebra Carrier) :=
  (model rest).cast none .real .bf16 ((model rest).literal none .real 1.0)

theorem original5_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (original5Execution rest initial).val.mem "vto_copy_1" i.val=Cell.mk .bool (decide ((Cell.read .int (initial.mem "vscatter" (i.val/16%128*17+i.val%16)))≠(0 : Int))) := by
  simp only [original5Execution]
  rw [dense_at 2048 "vto_copy_1" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,oneValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  simp only [decide_not] <;> rfl
#axiomsClean original5_at

theorem original5_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original5.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_1" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original5Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest initial).property)
  rw [same]
  simp only [original5Execution]
  rw [dense_frame 2048 "vto_copy_1" _ _ q offset outside]
#axiomsClean original5_frame_run

theorem original6_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (original6Execution rest initial).val.mem "vto_copy_2" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "vto_copy_1" (index 128 16 i.val))) then oneValue rest else zeroValue rest) := by
  simp only [original6Execution]
  rw [dense_at 2048 "vto_copy_2" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,oneValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean original6_at

theorem original6_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original6.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_2" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original6Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest initial).property)
  rw [same]
  simp only [original6Execution]
  rw [dense_frame 2048 "vto_copy_2" _ _ q offset outside]
#axiomsClean original6_frame_run

theorem original7_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (original7Execution rest initial).val.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vto_copy_2" (index 128 16 i.val)))) := by
  simp only [original7Execution]
  rw [dense_at 2048 "out" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,oneValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean original7_at

theorem original7_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original7.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original7Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original7Execution rest initial).property)
  rw [same]
  simp only [original7Execution]
  rw [dense_frame 2048 "out" _ _ q offset outside]
#axiomsClean original7_frame_run

theorem candidate1_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (candidate1Execution rest initial).val.mem "candidate_vany_1" i.val=Cell.mk .bool (decide (0<rowCount initial i)) := by
  simp only [candidate1Execution]
  rw [dense_at 2048 "candidate_vany_1" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,oneValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean candidate1_at

theorem candidate1_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate1.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vany_1" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest initial).property)
  rw [same]
  simp only [candidate1Execution]
  rw [dense_frame 2048 "candidate_vany_1" _ _ q offset outside]
#axiomsClean candidate1_frame_run

theorem candidate2_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (candidate2Execution rest initial).val.mem "candidate_vto_copy" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "candidate_vany_1" (index 128 16 i.val))) then oneValue rest else zeroValue rest) := by
  simp only [candidate2Execution]
  rw [dense_at 2048 "candidate_vto_copy" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,oneValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean candidate2_at

theorem candidate2_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate2.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest initial).property)
  rw [same]
  simp only [candidate2Execution]
  rw [dense_frame 2048 "candidate_vto_copy" _ _ q offset outside]
#axiomsClean candidate2_frame_run

theorem candidate3_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (candidate3Execution rest initial).val.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vto_copy" (index 128 16 i.val)))) := by
  simp only [candidate3Execution]
  rw [dense_at 2048 "out" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,cast_same,zeroValue,oneValue,index,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try simp only [decide_eq_true_eq]
  try rfl
#axiomsClean candidate3_at

theorem candidate3_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate3.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest initial).property)
  rw [same]
  simp only [candidate3Execution]
  rw [dense_frame 2048 "out" _ _ q offset outside]
#axiomsClean candidate3_frame_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original5_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original5.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "vto_copy_1" i.val=Cell.mk .bool (decide ((Cell.read .int (initial.mem "vscatter" (i.val/16%128*17+i.val%16)))≠(0 : Int))) := by
  have same : final=(original5Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest initial).property)
  rw [same]
  exact original5_at rest initial i
#axiomsClean original5_at_run

theorem original6_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original6.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "vto_copy_2" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "vto_copy_1" (index 128 16 i.val))) then oneValue rest else zeroValue rest) := by
  have same : final=(original6Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest initial).property)
  rw [same]
  exact original6_at rest initial i
#axiomsClean original6_at_run

theorem original7_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original7.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vto_copy_2" (index 128 16 i.val)))) := by
  have same : final=(original7Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original7Execution rest initial).property)
  rw [same]
  exact original7_at rest initial i
#axiomsClean original7_at_run

theorem candidate1_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate1.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "candidate_vany_1" i.val=Cell.mk .bool (decide (0<rowCount initial i)) := by
  have same : final=(candidate1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest initial).property)
  rw [same]
  exact candidate1_at rest initial i
#axiomsClean candidate1_at_run

theorem candidate2_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate2.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "candidate_vto_copy" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "candidate_vany_1" (index 128 16 i.val))) then oneValue rest else zeroValue rest) := by
  have same : final=(candidate2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest initial).property)
  rw [same]
  exact candidate2_at rest initial i
#axiomsClean candidate2_at_run

theorem candidate3_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate3.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vto_copy" (index 128 16 i.val)))) := by
  have same : final=(candidate3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest initial).property)
  rw [same]
  exact candidate3_at rest initial i
#axiomsClean candidate3_at_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def regValue (s : State Carrier) (i : Fin 2176) :=
  ((s.regs .int [2176] "r4_value").getD (fun _ => default)) (i,PUnit.unit)

theorem prefix_mem_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) scatterPrefix initial=some final) : final.mem=initial.mem := by
  have same : final=(prefixExecution rest initial).val :=
    Option.some.inj (executed.symm.trans (prefixExecution rest initial).property)
  rw [same]
  rfl

theorem body_mem_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (h : Headers initial) (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n))
    (executed : run (model rest) scatterBody initial=some final) : final.mem=initial.mem := by
  have same : final=(bodyExecution rest n initial h hn).val :=
    Option.some.inj (executed.symm.trans (bodyExecution rest n initial h hn).property)
  rw [same]
  rfl

theorem body_value_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (h : Headers initial) (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n))
    (executed : run (model rest) scatterBody initial=some final) (i : Fin 2176) :
    regValue final i =
      if decide (Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+n%4)) = (i.val%17 : Nat)) then
        (1 : Int) else regValue initial i := by
  have same : final=(bodyExecution rest n initial h hn).val :=
    Option.some.inj (executed.symm.trans (bodyExecution rest n initial h hn).property)
  rw [same]
  simp only [bodyExecution,regValue,State.setReg,h.val]
  try simp only [ofFloat,toFloat,numeric,numericEq,integralMod,integralFloorDiv,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  simp only [ite_true,dite_true,Option.getD_some,decide_eq_true_eq,Int.natCast_emod]
  rfl

theorem scatter_trace_mem (rest : Algebra Carrier) (initial : State Carrier) (t : ScatterTrace rest initial) :
    t.s3.mem=initial.mem := by
  have hi : Headers t.p := prefix_headers_run rest initial t.p t.hp
  have i0 := lane_headers t.p hi 0
  have l0 := lane_reg t.p 0
  have h0 := body_headers_run rest 0 _ _ i0 l0 t.h0
  have m0 := body_mem_run rest 0 _ _ i0 l0 t.h0
  have i1 := lane_headers t.s0 h0 1
  have l1 := lane_reg t.s0 1
  have h1 := body_headers_run rest 1 _ _ i1 l1 t.h1
  have m1 := body_mem_run rest 1 _ _ i1 l1 t.h1
  have i2 := lane_headers t.s1 h1 2
  have l2 := lane_reg t.s1 2
  have h2 := body_headers_run rest 2 _ _ i2 l2 t.h2
  have m2 := body_mem_run rest 2 _ _ i2 l2 t.h2
  have i3 := lane_headers t.s2 h2 3
  have l3 := lane_reg t.s2 3
  have m3 := body_mem_run rest 3 _ _ i3 l3 t.h3
  simpa only [State.setReg] using m3.trans (m2.trans (m1.trans (m0.trans (prefix_mem_run rest initial t.p t.hp))))

theorem suffix_at (rest : Algebra Carrier) (initial : State Carrier) (h : Headers initial) (i : Fin 2176) :
    (suffixExecution rest initial h).val.mem "vscatter" i.val=Cell.mk .int (regValue initial i) := by
  simp only [suffixExecution]
  rw [dense_at 2176 "vscatter" _ _ i.val i.isLt]
  simp only [regValue,h.val,Option.getD_some,ofFloat,toFloat,id_eq]

#axiomsClean prefix_mem_run
#axiomsClean body_mem_run
#axiomsClean body_value_at_run
#axiomsClean scatter_trace_mem
#axiomsClean suffix_at
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev scatterHit (initial : State Carrier) (i : Fin 2176) : Prop :=
  Cell.read .int (initial.mem "vwhere" (i.val/17%128*4))=(i.val%17 : Nat) ∨
  Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+1))=(i.val%17 : Nat) ∨
  Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+2))=(i.val%17 : Nat) ∨
  Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+3))=(i.val%17 : Nat)

theorem four_select (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    (if d then (1 : Int) else if c then 1 else if b then 1 else if a then 1 else 0)=
      (if a ∨ b ∨ c ∨ d then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha,hb,hc,hd]

theorem lane_value (initial : State Carrier) (n : Nat) (i : Fin 2176) :
    regValue (initial.setReg "r4_lane" .nat [] (fun _ => n)) i=regValue initial i := by
  simp [regValue,State.setReg]

theorem prefix_value_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) scatterPrefix initial=some final) (i : Fin 2176) :
    regValue final i=0 := by
  have same : final=(prefixExecution rest initial).val :=
    Option.some.inj (executed.symm.trans (prefixExecution rest initial).property)
  rw [same]
  rfl

theorem scatter_value (rest : Algebra Carrier) (initial : State Carrier)
    (t : ScatterTrace rest initial) (i : Fin 2176) :
    regValue t.s3 i=if scatterHit initial i then 1 else 0 := by
  have hp := prefix_headers_run rest initial t.p t.hp
  have h0 := body_headers_run rest 0 _ _ (lane_headers t.p hp 0) (lane_reg t.p 0) t.h0
  have h1 := body_headers_run rest 1 _ _ (lane_headers t.s0 h0 1) (lane_reg t.s0 1) t.h1
  have h2 := body_headers_run rest 2 _ _ (lane_headers t.s1 h1 2) (lane_reg t.s1 2) t.h2
  have m0 := body_mem_run rest 0 _ _ (lane_headers t.p hp 0) (lane_reg t.p 0) t.h0
  have m1 := body_mem_run rest 1 _ _ (lane_headers t.s0 h0 1) (lane_reg t.s0 1) t.h1
  have m2 := body_mem_run rest 2 _ _ (lane_headers t.s1 h1 2) (lane_reg t.s1 2) t.h2
  change t.s0.mem=t.p.mem at m0
  change t.s1.mem=t.s0.mem at m1
  change t.s2.mem=t.s1.mem at m2
  have mp := prefix_mem_run rest initial t.p t.hp
  have v0 := body_value_at_run rest 0 _ _ (lane_headers t.p hp 0) (lane_reg t.p 0) t.h0 i
  have v1 := body_value_at_run rest 1 _ _ (lane_headers t.s0 h0 1) (lane_reg t.s0 1) t.h1 i
  have v2 := body_value_at_run rest 2 _ _ (lane_headers t.s1 h1 2) (lane_reg t.s1 2) t.h2 i
  have v3 := body_value_at_run rest 3 _ _ (lane_headers t.s2 h2 3) (lane_reg t.s2 3) t.h3 i
  simp only [lane_value] at v0 v1 v2 v3
  simp only [State.setReg, decide_eq_true_eq] at v0 v1 v2 v3
  rw [m2,m1,m0,mp] at v3
  rw [m1,m0,mp] at v2
  rw [m0,mp] at v1
  rw [mp] at v0
  rw [v3,v2,v1,v0,prefix_value_at_run rest initial t.p t.hp i]
  simpa only [scatterHit,Nat.zero_mod,Nat.add_zero,show 1%4=1 by decide,
    show 2%4=2 by decide,show 3%4=3 by decide] using
    four_select
      (Cell.read .int (initial.mem "vwhere" (i.val/17%128*4))=(i.val%17 : Nat))
      (Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+1))=(i.val%17 : Nat))
      (Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+2))=(i.val%17 : Nat))
      (Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+3))=(i.val%17 : Nat))

theorem scatter_output (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original4.surfaceBody initial=some final) (i : Fin 2176) :
    final.mem "vscatter" i.val=Cell.mk .int (if scatterHit initial i then 1 else 0) := by
  obtain ⟨t⟩ : Nonempty (ScatterTrace rest initial) := ⟨scatterTrace rest initial⟩
  let expected := (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).val
  have ran : run (model rest) original4.surfaceBody initial=some expected := by
    rw [scatter_code,←List.append_assoc,run_append,scatter_range_run rest initial t]
    simp only [Option.bind_some]
    exact (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).property
  have same : final=expected := Option.some.inj (executed.symm.trans ran)
  rw [same]
  exact (suffix_at rest t.s3 (scatter_trace_headers rest initial t) i).trans
    (congrArg (Cell.mk .int) (scatter_value rest initial t i))

#axiomsClean four_select
#axiomsClean lane_value
#axiomsClean prefix_value_at_run
#axiomsClean scatter_value
#axiomsClean scatter_output
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open scoped BigOperators Classical

theorem rowCount_four (initial : State Carrier) (i : Fin 2048) :
    rowCount initial i=
      (((if flag initial i 0 then 1 else 0)+(if flag initial i 1 then 1 else 0)+
        (if flag initial i 2 then 1 else 0)+(if flag initial i 3 then 1 else 0) : Nat)%4294967296) := by
  simp only [rowCount, TileShape.discreteBoolSum, TileShape.boolCount32]
  change ((∑ k : Fin 4, if flag initial i k then (1 : Nat) else 0) % 4294967296) = _
  rw [Fin.sum_univ_four]

theorem rowCount_positive (initial : State Carrier) (i : Fin 2048) :
    (0<rowCount initial i) ↔
      (flag initial i 0=Bool.true ∨ flag initial i 1=Bool.true ∨
       flag initial i 2=Bool.true ∨ flag initial i 3=Bool.true) := by
  rw [rowCount_four]
  exact count4_positive _ _ _ _

#axiomsClean rowCount_four
#axiomsClean rowCount_positive
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open scoped Classical

def selected (initial : State Carrier) (i : Fin 2048) (k : Nat) : Prop :=
  Cell.read .int (initial.mem "input0" (i.val/16%128*4+k))=(i.val%16 : Nat)
def hit (initial : State Carrier) (i : Fin 2048) : Prop :=
  selected initial i 0 ∨ selected initial i 1 ∨ selected initial i 2 ∨ selected initial i 3

def scatterOffset (i : Fin 2048) : Fin 2176 :=
  ⟨i.val/16%128*17+i.val%16,by have hi:=i.isLt;omega⟩

theorem scatter_row (i : Fin 2048) : (scatterOffset i).val/17%128=i.val/16%128 := by
  have hi:=i.isLt
  simp only [scatterOffset]
  omega

theorem scatter_col (i : Fin 2048) : (scatterOffset i).val%17=i.val%16 := by
  have hi:=i.isLt
  simp only [scatterOffset]
  omega

theorem sanitized_input (rest : Algebra Carrier) (initial : State Carrier)
    (o : PrefixTrace rest initial) (row : Nat) (k : Fin 4) :
    Cell.read .int (o.s3.mem "vwhere" (row%128*4+k.val))=
      sanitize (Cell.read .int (initial.mem "input0" (row%128*4+k.val))) := by
  have bound : row%128*4+k.val<512 := by have hk:=k.isLt;omega
  rw [original_sanitized rest initial o ⟨_,bound⟩]
  rfl

theorem original_hit (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (i : Fin 2048) :
    scatterHit o.s3 (scatterOffset i) ↔ hit initial i := by
  change scatterHit (prefixOfOriginal rest initial o).s3 (scatterOffset i) ↔ hit initial i
  simp only [scatterHit,scatter_row,scatter_col]
  have h0 := sanitized_input rest initial (prefixOfOriginal rest initial o) (i.val/16) (0 : Fin 4)
  have h1 := sanitized_input rest initial (prefixOfOriginal rest initial o) (i.val/16) (1 : Fin 4)
  have h2 := sanitized_input rest initial (prefixOfOriginal rest initial o) (i.val/16) (2 : Fin 4)
  have h3 := sanitized_input rest initial (prefixOfOriginal rest initial o) (i.val/16) (3 : Fin 4)
  simp only [Fin.val_zero, Nat.add_zero] at h0
  simp only [show ((1 : Fin 4).val) = 1 by decide, show ((2 : Fin 4).val) = 2 by decide,
    show ((3 : Fin 4).val) = 3 by decide] at h1 h2 h3
  rw [h0,h1,h2,h3]
  simp only [hit,selected,Nat.add_zero,sanitize_match _ ⟨i.val%16,Nat.mod_lt _ (by decide)⟩]

theorem original_flag (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (i : Fin 2048) :
    o.s5.mem "vto_copy_1" i.val=Cell.mk .bool (decide (hit initial i)) := by
  rw [original5_at_run rest o.s4 o.s5 o.h5 i]
  change Cell.mk .bool (decide (Cell.read .int (o.s4.mem "vscatter" (scatterOffset i).val)≠0))=_
  rw [scatter_output rest o.s3 o.s4 o.h4 (scatterOffset i)]
  simp only [Cell.read_same,original_hit rest initial o i]
  by_cases hh : hit initial i <;> simp [hh]

theorem original_output (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (i : Fin 2048) :
    o.s7.mem "out" i.val=Cell.mk .bf16 (if hit initial i then oneValue rest else zeroValue rest) := by
  rw [original7_at_run rest o.s6 o.s7 o.h7 i]
  simp only [index_eq 128 16 (by decide) i]
  rw [original6_at_run rest o.s5 o.s6 o.h6 i]
  simp only [index_eq 128 16 (by decide) i]
  rw [original_flag rest initial o i]
  simp only [Cell.read_same,decide_eq_true_eq]

theorem candidate_flag (rest : Algebra Carrier) (initial : State Carrier)
    (c : CandidateTrace rest initial) (i : Fin 2048) (k : Fin 4) :
    flag c.s0 i k=decide (selected initial i k.val) := by
  have hi:=i.isLt
  have hk:=k.isLt
  have bound : i.val/16%128*64+k.val*16+i.val%16<8192 := by omega
  have a := candidate0_at_run rest initial c.s0 c.h0 ⟨_,bound⟩
  have row : (i.val/16%128*64+k.val*16+i.val%16)/64%128*4+
      (i.val/16%128*64+k.val*16+i.val%16)/16%4=i.val/16%128*4+k.val := by omega
  have col : (i.val/16%128*64+k.val*16+i.val%16)%16=i.val%16 := by omega
  simp only [Fin.val_mk,row,col] at a
  unfold flag
  rw [Nat.mod_eq_of_lt hk,a]
  simp only [Cell.read_same]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, selected]

theorem candidate_any (rest : Algebra Carrier) (initial : State Carrier)
    (c : CandidateTrace rest initial) (i : Fin 2048) :
    c.s1.mem "candidate_vany_1" i.val=Cell.mk .bool (decide (hit initial i)) := by
  rw [candidate1_at_run rest c.s0 c.s1 c.h1 i]
  apply congrArg (Cell.mk .bool)
  apply Bool.decide_congr
  rw [rowCount_positive]
  simp only [candidate_flag rest initial c i,decide_eq_true_eq,hit]
  rfl

theorem candidate_output (rest : Algebra Carrier) (initial : State Carrier)
    (c : CandidateTrace rest initial) (i : Fin 2048) :
    c.s3.mem "out" i.val=Cell.mk .bf16 (if hit initial i then oneValue rest else zeroValue rest) := by
  rw [candidate3_at_run rest c.s2 c.s3 c.h3 i]
  simp only [index_eq 128 16 (by decide) i]
  rw [candidate2_at_run rest c.s1 c.s2 c.h2 i]
  simp only [index_eq 128 16 (by decide) i]
  rw [candidate_any rest initial c i]
  simp only [Cell.read_same,decide_eq_true_eq]

theorem outputs_equal (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (c : CandidateTrace rest initial) (i : Fin 2048) :
    o.s7.mem "out" i.val=c.s3.mem "out" i.val := by
  rw [original_output rest initial o i,candidate_output rest initial c i]

#axiomsClean scatterOffset
#axiomsClean scatter_row
#axiomsClean scatter_col
#axiomsClean sanitized_input
#axiomsClean original_hit
#axiomsClean original_flag
#axiomsClean original_output
#axiomsClean candidate_flag
#axiomsClean candidate_any
#axiomsClean candidate_output
#axiomsClean outputs_equal
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.IO.FP.admissible α

structure Capacity (bounds : RegionName → Nat) : Prop where
  b0 : 512≤bounds "input0"
  b1 : 2048≤bounds "out"
  b2 : 512≤bounds "vne"
  b3 : 512≤bounds "vlt"
  b4 : 512≤bounds "vbitwise_and"
  b5 : 512≤bounds "vwhere"
  b6 : 2176≤bounds "vscatter"
  b7 : 2048≤bounds "vto_copy_1"
  b8 : 2048≤bounds "vto_copy_2"
  b9 : 8192≤bounds "candidate_veq"
  b10 : 2048≤bounds "candidate_vany_1"
  b11 : 2048≤bounds "candidate_vto_copy"

theorem capacity_io (vals : (io Carrier).Inputs) (bounds : RegionName → Nat)
    (bounded : (io Carrier).InBounds bounds vals) : Capacity bounds := by
  constructor
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "input0" :=
      bounded.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 2048)
    intro i
    have h : TileShape.linearIndex [2048] (i,PUnit.unit)<bounds "out" :=
      bounded.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vne" :=
      bounded.2.2.2 (0 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vlt" :=
      bounded.2.2.2 (1 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vbitwise_and" :=
      bounded.2.2.2 (2 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vwhere" :=
      bounded.2.2.2 (3 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 2176)
    intro i
    have h : TileShape.linearIndex [2176] (i,PUnit.unit)<bounds "vscatter" :=
      bounded.2.2.2 (4 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 2048)
    intro i
    have h : TileShape.linearIndex [2048] (i,PUnit.unit)<bounds "vto_copy_1" :=
      bounded.2.2.2 (5 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 2048)
    intro i
    have h : TileShape.linearIndex [2048] (i,PUnit.unit)<bounds "vto_copy_2" :=
      bounded.2.2.2 (6 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit)<bounds "candidate_veq" :=
      bounded.2.2.2 (7 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 2048)
    intro i
    have h : TileShape.linearIndex [2048] (i,PUnit.unit)<bounds "candidate_vany_1" :=
      bounded.2.2.2 (8 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 2048)
    intro i
    have h : TileShape.linearIndex [2048] (i,PUnit.unit)<bounds "candidate_vto_copy" :=
      bounded.2.2.2 (9 : Fin 10) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacity_io

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original0.surfaceBody initial := by
  have h0 : 512≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vne" := wide.b2
  simp [original0,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original0_safe

theorem original1_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original1.surfaceBody initial := by
  have h0 : 512≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vlt" := wide.b3
  simp [original1,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original1_safe

theorem original2_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original2.surfaceBody initial := by
  have h0 : 512≤bounds "vne" := wide.b2
  have h1 : 512≤bounds "vlt" := wide.b3
  have h2 : 512≤bounds "vbitwise_and" := wide.b4
  simp [original2,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le h1
  · intro i
    exact i.isLt.trans_le h2
#axiomsClean original2_safe

theorem original3_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original3.surfaceBody initial := by
  have h0 : 512≤bounds "vbitwise_and" := wide.b4
  have h1 : 512≤bounds "input0" := wide.b0
  have h2 : 512≤bounds "vwhere" := wide.b5
  simp [original3,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le h1
  · intro i
    exact i.isLt.trans_le h2
#axiomsClean original3_safe

theorem original5_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original5.surfaceBody initial := by
  have h0 : 2176≤bounds "vscatter" := wide.b6
  have h1 : 2048≤bounds "vto_copy_1" := wide.b7
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 17 (i.val/16) (i.val%16) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt ((Nat.mod_lt i.val (by decide : 0<16)).trans (by decide : 16<17))] at whole
    exact whole.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original5_safe

theorem original6_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original6.surfaceBody initial := by
  have h0 : 2048≤bounds "vto_copy_1" := wide.b7
  have h1 : 2048≤bounds "vto_copy_2" := wide.b8
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/16) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original6_safe

theorem original7_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original7.surfaceBody initial := by
  have h0 : 2048≤bounds "vto_copy_2" := wide.b8
  have h1 : 2048≤bounds "out" := wide.b1
  simp [original7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/16) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original7_safe

theorem candidate0_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate0.surfaceBody initial := by
  have h0 : 512≤bounds "input0" := wide.b0
  have h1 : 8192≤bounds "candidate_veq" := wide.b9
  simp [candidate0,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph.candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/64) (i.val/16) (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate0_safe

theorem candidate1_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate1.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_veq" := wide.b9
  have h1 : 2048≤bounds "candidate_vany_1" := wide.b10
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  simp [Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Region.cast]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have sub := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 4 16 k.val i.val (by decide) (by decide)
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 64 (i.val/16) (k.val%4*16+i.val%16) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt sub] at whole
    simpa only [Nat.add_assoc] using whole.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate1_safe

theorem candidate2_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate2.surfaceBody initial := by
  have h0 : 2048≤bounds "candidate_vany_1" := wide.b10
  have h1 : 2048≤bounds "candidate_vto_copy" := wide.b11
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/16) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate2_safe

theorem candidate3_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate3.surfaceBody initial := by
  have h0 : 2048≤bounds "candidate_vto_copy" := wide.b11
  have h1 : 2048≤bounds "out" := wide.b1
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/16) i.val (by decide) (by decide)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate3_safe

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem scatter_prefix_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds scatterPrefix initial := by
  simp [scatterPrefix,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind]
  try simp [Safety.safeOp.eq_def]

theorem scatter_body_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (n : Nat) (initial : State Carrier) (h : Headers initial)
    (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n)) :
    Safety.traceSafeList (model rest) bounds scatterBody initial := by
  have hv : 512≤bounds "vwhere" := wide.b5
  simp [scatterBody,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,hn,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    integralMod,integralFloorDiv,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt
      128 4 (i.val/17) n (by decide) (by decide)).trans_le hv

theorem scatter_suffix_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) (h : Headers initial) :
    Safety.traceSafeList (model rest) bounds scatterSuffix initial := by
  have hw : 2176≤bounds "vscatter" := wide.b6
  simp [scatterSuffix,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,State.setReg,numeric,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop,store,
    State.scatter_regs]
  try simp [Safety.safeOp.eq_def]
  intro i
  exact i.isLt.trans_le hw

theorem original4_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) : Safety.traceSafeList (model rest) bounds original4.surfaceBody initial := by
  obtain ⟨t⟩ : Nonempty (ScatterTrace rest initial) := ⟨scatterTrace rest initial⟩
  have prefixRangeSafe : Safety.traceSafeList (model rest) bounds
      (scatterPrefix ++ [.forRangeDyn "r4_lane" (.constNat 0) (.constNat 4) (.constNat 1) scatterBody]) initial := by
    rw [Safety.traceSafeList_append]
    refine ⟨scatter_prefix_safe rest bounds initial,?_⟩
    intro after executed
    have same : after=t.p := Option.some.inj (executed.symm.trans t.hp)
    subst after
    have safeRange : Safety.rangeSafe (model rest) bounds "r4_lane" 0 4 1 scatterBody t.p := by
      apply Safety.rangeSafe_of_invariant (model rest) bounds "r4_lane" 4 1 scatterBody
        (fun _ s => Nonempty (Headers s))
      · intro q active s hs
        obtain ⟨h⟩ := hs
        exact scatter_body_safe rest bounds wide q _ (lane_headers s h q) (lane_reg s q)
      · intro q active s hs u ran
        obtain ⟨h⟩ := hs
        exact ⟨body_headers_run rest q _ u (lane_headers s h q) (lane_reg s q) ran⟩
      · exact ⟨prefix_headers_run rest initial t.p t.hp⟩
    simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeOp,evalOp_unfold,step]
    refine ⟨safeRange,?_⟩
    split <;> trivial
  rw [scatter_code,←List.append_assoc,Safety.traceSafeList_append]
  refine ⟨prefixRangeSafe,?_⟩
  intro after executed
  have same : after=t.s3 := Option.some.inj (executed.symm.trans (scatter_range_run rest initial t))
  subst after
  exact scatter_suffix_safe rest bounds wide t.s3 (scatter_trace_headers rest initial t)

#axiomsClean scatter_prefix_safe
#axiomsClean scatter_body_safe
#axiomsClean scatter_suffix_safe
#axiomsClean original4_safe
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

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
  rw [Safety.traceSafeList_append]
  refine ⟨original6_safe rest bounds wide t.s5,?_⟩
  intro z6 hz6
  have same6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  exact original7_safe rest bounds wide t.s6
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

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original4_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original4.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vscatter" ∨ 2176≤offset) :
    final.mem q offset=initial.mem q offset := by
  obtain ⟨t⟩ : Nonempty (ScatterTrace rest initial) := ⟨scatterTrace rest initial⟩
  let expected := (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).val
  have ran : run (model rest) original4.surfaceBody initial=some expected := by
    rw [scatter_code,←List.append_assoc,run_append,scatter_range_run rest initial t]
    simp only [Option.bind_some]
    exact (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).property
  have same : final=expected := Option.some.inj (executed.symm.trans ran)
  rw [same]
  change (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).val.mem q offset=initial.mem q offset
  simp only [suffixExecution]
  rw [dense_frame 2176 "vscatter" _ _ q offset outside]
  rw [scatter_trace_mem rest initial t]
#axiomsClean original4_frame_run

theorem original_trace_frame (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vne" ∨ 512≤offset)
    (h1 : q≠"vlt" ∨ 512≤offset)
    (h2 : q≠"vbitwise_and" ∨ 512≤offset)
    (h3 : q≠"vwhere" ∨ 512≤offset)
    (h4 : q≠"vscatter" ∨ 2176≤offset)
    (h5 : q≠"vto_copy_1" ∨ 2048≤offset)
    (h6 : q≠"vto_copy_2" ∨ 2048≤offset)
    (h7 : q≠"out" ∨ 2048≤offset)
    : t.s7.mem q offset=initial.mem q offset := by
  rw [original7_frame_run rest t.s6 t.s7 t.h7 q offset h7,
    original6_frame_run rest t.s5 t.s6 t.h6 q offset h6,
    original5_frame_run rest t.s4 t.s5 t.h5 q offset h5,
    original4_frame_run rest t.s3 t.s4 t.h4 q offset h4,
    original3_frame_run rest t.s2 t.s3 t.h3 q offset h3,
    original2_frame_run rest t.s1 t.s2 t.h2 q offset h2,
    original1_frame_run rest t.s0 t.s1 t.h1 q offset h1,
    original0_frame_run rest initial t.s0 t.h0 q offset h0]
#axiomsClean original_trace_frame

theorem candidate_trace_frame (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_veq" ∨ 8192≤offset)
    (h1 : q≠"candidate_vany_1" ∨ 2048≤offset)
    (h2 : q≠"candidate_vto_copy" ∨ 2048≤offset)
    (h3 : q≠"out" ∨ 2048≤offset)
    : t.s3.mem q offset=initial.mem q offset := by
  rw [candidate3_frame_run rest t.s2 t.s3 t.h3 q offset h3,
    candidate2_frame_run rest t.s1 t.s2 t.h2 q offset h2,
    candidate1_frame_run rest t.s0 t.s1 t.h1 q offset h1,
    candidate0_frame_run rest initial t.s0 t.h0 q offset h0]
#axiomsClean candidate_trace_frame

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource else originalSource

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

theorem equivalent (rest : Algebra Carrier)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed domain ≡[R] pipeline rest Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change (io Carrier).InBounds bounds vals at boundedIO
  have wide := capacity_io vals bounds boundedIO
  let job : Invocation Carrier :=
    {kernel := source Bool.false, backend := model rest, pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  refine ⟨?_,?_,left.s7,right.s3,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe rest bounds wide seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe rest bounds wide seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using original_trace_run rest seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using candidate_trace_run rest seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s7.mem "out" (TileShape.linearIndex [2048] j))=
      mapCell id (right.s3.mem "out" (TileShape.linearIndex [2048] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal rest seed left right j.1)
  · intro q offset outside
    change (io Carrier).Outside vals q offset at outside
    have ovne := outside_of_lanes (n := 512) q "vne" offset fun i => by
      have h : q≠"vne" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (0 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlt := outside_of_lanes (n := 512) q "vlt" offset fun i => by
      have h : q≠"vlt" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (1 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovbitwise_and := outside_of_lanes (n := 512) q "vbitwise_and" offset fun i => by
      have h : q≠"vbitwise_and" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (2 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovwhere := outside_of_lanes (n := 512) q "vwhere" offset fun i => by
      have h : q≠"vwhere" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (3 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovscatter := outside_of_lanes (n := 2176) q "vscatter" offset fun i => by
      have h : q≠"vscatter" ∨ offset≠TileShape.linearIndex [2176] (i,PUnit.unit) :=
        outside.2 (4 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_1 := outside_of_lanes (n := 2048) q "vto_copy_1" offset fun i => by
      have h : q≠"vto_copy_1" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (5 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_2 := outside_of_lanes (n := 2048) q "vto_copy_2" offset fun i => by
      have h : q≠"vto_copy_2" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (6 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 2048) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame rest seed left q offset ovne ovlt ovbitwise_and ovwhere ovscatter ovto_copy_1 ovto_copy_2 oout
  · intro q offset outside
    change (io Carrier).Outside vals q offset at outside
    have ocandidate_veq := outside_of_lanes (n := 8192) q "candidate_veq" offset fun i => by
      have h : q≠"candidate_veq" ∨ offset≠TileShape.linearIndex [8192] (i,PUnit.unit) :=
        outside.2 (7 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vany_1 := outside_of_lanes (n := 2048) q "candidate_vany_1" offset fun i => by
      have h : q≠"candidate_vany_1" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (8 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy := outside_of_lanes (n := 2048) q "candidate_vto_copy" offset fun i => by
      have h : q≠"candidate_vto_copy" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (9 : Fin 10) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 2048) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame rest seed right q offset ocandidate_veq ocandidate_vany_1 ocandidate_vto_copy oout

#axiomsClean equivalent

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_map.SourceGraph

import bench.support.FP.PointwiseScratch
import VeriTile.Triton.Float.PrecisionIdentityLaws
import VeriTile.Meta.Disprove
import VeriTile.Triton.Float.GuardedProgramIO
import Mathlib.Tactic.FinCases


namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

abbrev Carrier := FP.PrecisionIdentityLaws.CastValue
abbrev zero16 := FP.Value.zero .bf16
abbrev negZero16 := FP.Value.zero .bf16 Bool.true
abbrev zero32 := FP.Value.zero .fp32

def model (rest : Algebra Carrier) : Algebra Carrier := by
  classical
  exact {rest with
    literal := fun p dtype value =>
      if value=0 then if dtype=.bf16 then .inl zero16 else .inr zero32
      else rest.literal p dtype value
    cast := fun p src dst value =>
      if src=dst then value else match src,dst,value with
      | .bf16,.fp32,.inl x | .bf16,.real,.inl x => .inr (FP.cast .fp32 .ieeeValue x)
      | .fp32,.bf16,.inr x | .real,.bf16,.inr x => .inl (FP.cast .bf16 .ieeeValue x)
      | _,_,_ => rest.cast p src dst value
    binary := fun p dtype operation left right =>
      match dtype,operation,left,right with
      | .bf16,.add,.inl x,.inl y => .inl (FP.add .ieeeValue x y)
      | _,_,_,_ => rest.binary p dtype operation left right }

@[simp] theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (x : Carrier) :
    (model rest).cast p .bf16 .bf16 x = x := by simp [model]
@[simp] theorem zero_cast (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).cast p .real .bf16 ((model rest).literal p .real 0) = .inl zero16 := by
  simp only [model,ite_true]
  have h : FP.cast .bf16 .ieeeValue zero32 = zero16 := by decide +kernel
  simp [h]
@[simp] theorem add_zero_neg (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).binary p .bf16 .add (.inl zero16) (.inl negZero16) = .inl zero16 := by
  change Sum.inl (FP.add .ieeeValue zero16 negZero16) = Sum.inl zero16
  congr 1
  decide +kernel


def originalSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vcat_8_ptr : RegionName := "vcat_8"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where((r0_z % $(32)) < $(16), tl.load($(input0_ptr) + ((((r0_z / $(49152)) % $(2)) * $(98304)) + (((r0_z / $(4096)) % $(12)) * $(8192)) + (((r0_z / $(32)) % $(128)) * $(64)) + ((((r0_z % $(32)) - $(0)) + $(24)) % $(64))), dtype=tl.bfloat16), tl.load($(input0_ptr) + ((((r0_z / $(49152)) % $(2)) * $(98304)) + (((r0_z / $(4096)) % $(12)) * $(8192)) + (((r0_z / $(32)) % $(128)) * $(64)) + ((((r0_z % $(32)) - $(16)) + $(48)) % $(64))), dtype=tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vcat_8_ptr) + r0_z, r0_value)
    z = tl.arange($(n))
    value = tl.load($(vcat_8_ptr) + ((((z / $(49152)) % $(2)) * $(49152)) + (((z / $(4096)) % $(12)) * $(4096)) + (((z / $(32)) % $(128)) * $(32)) + (z % $(32))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def originalExecution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (originalSource n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

#axiomsClean originalExecution

def candidateSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where((((r0_z % $(32)) >= $(16)) & ((r0_z % $(32)) < $(32)) & (((r0_z % $(32)) - $(16)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r0_z / $(384)) % $(2)) * $(98304)) + (((r0_z / $(32)) % $(12)) * $(8192)) + (((r0_z / $(768)) % $(128)) * $(64)) + ((((r0_z % $(32)) - $(16)) + $(48)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vslice_backward_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(n))
    r1_value = tl.where((((r1_z % $(32)) >= $(0)) & ((r1_z % $(32)) < $(16)) & (((r1_z % $(32)) - $(0)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r1_z / $(384)) % $(2)) * $(98304)) + (((r1_z / $(32)) % $(12)) * $(8192)) + (((r1_z / $(768)) % $(128)) * $(64)) + ((((r1_z % $(32)) - $(0)) + $(24)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vslice_backward_1_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r2_z / $(768)) % $(128)) * $(768)) + (((r2_z / $(384)) % $(2)) * $(384)) + (((r2_z / $(32)) % $(12)) * $(32)) + (r2_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_1_ptr) + ((((r2_z / $(768)) % $(128)) * $(768)) + (((r2_z / $(384)) % $(2)) * $(384)) + (((r2_z / $(32)) % $(12)) * $(32)) + (r2_z % $(32))), dtype=tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vadd_2_ptr) + r2_z, r2_value)
    z = tl.arange($(n))
    value = tl.load($(candidate_vadd_2_ptr) + ((((z / $(32)) % $(128)) * $(768)) + (((z / $(49152)) % $(2)) * $(384)) + (((z / $(4096)) % $(12)) * $(32)) + (z % $(32))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidateExecution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidateSource n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

#axiomsClean candidateExecution

#axiomsClean cast_same
#axiomsClean zero_cast
#axiomsClean add_zero_neg
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (originalExecution rest n initial).val.mem "out" 0 =
      Cell.mk .bf16 ((model rest).cast none .bf16 .bf16 (Cell.read .bf16 (initial.mem "input0" 24))) := by
  simp only [originalExecution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [ofFloat,toFloat,integralMod,numeric,numericLt,numericLe,numericEq,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rw [dense_at n "vcat_8" _ _ 0 positive]
  simp only [Cell.read_same,ofFloat,toFloat,integralMod,numeric,numericLt,numericLe,numericEq,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  norm_num

theorem candidate_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier)
    (input : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl negZero16) :
    (candidateExecution rest n initial).val.mem "out" 0 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
  simp only [candidateExecution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [ofFloat,toFloat,integralMod,numeric,numericLt,numericLe,numericEq,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rw [dense_at n "candidate_vadd_2" _ _ 0 positive]
  simp only [id_eq,Cell.read_same,ofFloat,toFloat,integralMod,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rw [dense_other n "candidate_vslice_backward_1" _ _ "candidate_vslice_backward" 0 (by decide)]
  rw [dense_at n "candidate_vslice_backward" _ _ 0 positive,
      dense_at n "candidate_vslice_backward_1" _ _ 0 positive]
  simp only [id_eq,Cell.read_same,ofFloat,toFloat,integralMod,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  norm_num only
  rw [dense_other n "candidate_vslice_backward" _ _ "input0" 24 (by decide)]
  simp only [input,zero_cast,add_zero_neg,id_eq,true_and,false_and,and_true,↓reduceIte]


#axiomsClean original_at_zero
#axiomsClean candidate_at_zero
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original_safe (rest : Algebra Carrier) (n : Nat) (bounded : n ≤ 98304) (bounds : RegionName → Nat)
    (hx : 196608 ≤ bounds "input0")
    (h0 : 98304 ≤ bounds "vcat_8")
    (h1 : 98304 ≤ bounds "out")
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalSource n).surfaceBody initial := by
  simp [originalSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,State.scatter_regs]
  repeat' apply And.intro
  · intro i
    change ((((i.val / 49152) % 2) * 98304) + (((i.val / 4096) % 12) * 8192) + (((i.val / 32) % 128) * 64) + ((((i.val % 32) - 0) + 24) % 64)) < bounds "input0"
    have hi := i.isLt
    omega
  · intro i
    change ((((i.val / 49152) % 2) * 98304) + (((i.val / 4096) % 12) * 8192) + (((i.val / 32) % 128) * 64) + ((((i.val % 32) - 16) + 48) % 64)) < bounds "input0"
    have hi := i.isLt
    omega
  · intro i
    change i.val < bounds "vcat_8"
    have hi := i.isLt
    omega
  · intro i
    change ((((i.val / 49152) % 2) * 49152) + (((i.val / 4096) % 12) * 4096) + (((i.val / 32) % 128) * 32) + (i.val % 32)) < bounds "vcat_8"
    have hi := i.isLt
    omega
  · intro i
    change i.val < bounds "out"
    have hi := i.isLt
    omega

theorem candidate_safe (rest : Algebra Carrier) (n : Nat) (bounded : n ≤ 98304) (bounds : RegionName → Nat)
    (hx : 196608 ≤ bounds "input0")
    (h0 : 98304 ≤ bounds "candidate_vslice_backward")
    (h1 : 98304 ≤ bounds "candidate_vslice_backward_1")
    (h2 : 98304 ≤ bounds "candidate_vadd_2")
    (h3 : 98304 ≤ bounds "out")
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateSource n).surfaceBody initial := by
  simp [candidateSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,State.scatter_regs]
  repeat' apply And.intro
  · intro i
    change ((((i.val / 384) % 2) * 98304) + (((i.val / 32) % 12) * 8192) + (((i.val / 768) % 128) * 64) + ((((i.val % 32) - 16) + 48) % 64)) < bounds "input0"
    have hi := i.isLt
    omega
  · intro i
    change i.val < bounds "candidate_vslice_backward"
    have hi := i.isLt
    omega
  · intro i
    change ((((i.val / 384) % 2) * 98304) + (((i.val / 32) % 12) * 8192) + (((i.val / 768) % 128) * 64) + ((((i.val % 32) - 0) + 24) % 64)) < bounds "input0"
    have hi := i.isLt
    omega
  · intro i
    change i.val < bounds "candidate_vslice_backward_1"
    have hi := i.isLt
    omega
  · intro i
    change ((((i.val / 768) % 128) * 768) + (((i.val / 384) % 2) * 384) + (((i.val / 32) % 12) * 32) + (i.val % 32)) < bounds "candidate_vslice_backward"
    have hi := i.isLt
    omega
  · intro i
    change ((((i.val / 768) % 128) * 768) + (((i.val / 384) % 2) * 384) + (((i.val / 32) % 12) * 32) + (i.val % 32)) < bounds "candidate_vslice_backward_1"
    have hi := i.isLt
    omega
  · intro i
    change i.val < bounds "candidate_vadd_2"
    have hi := i.isLt
    omega
  · intro i
    change ((((i.val / 32) % 128) * 768) + (((i.val / 49152) % 2) * 384) + (((i.val / 4096) % 12) * 32) + (i.val % 32)) < bounds "candidate_vadd_2"
    have hi := i.isLt
    omega
  · intro i
    change i.val < bounds "out"
    have hi := i.isLt
    omega

#axiomsClean original_safe
#axiomsClean candidate_safe
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource 98304 else originalSource 98304

def io (α : Type) : ProgramIO α α where
  inputs := [⟨.bf16,[196608],"input0"⟩]
  outputs := [⟨.bf16,[98304],"out"⟩]
  scratch := [⟨.bf16,[98304],"vcat_8"⟩,⟨.bf16,[98304],"candidate_vslice_backward"⟩,
    ⟨.bf16,[98304],"candidate_vslice_backward_1"⟩,⟨.bf16,[98304],"candidate_vadd_2"⟩]
  buffers := ["input0","out","vcat_8","candidate_vslice_backward","candidate_vslice_backward_1","candidate_vadd_2"]
  read := fun _ _ j => TileShape.linearIndex _ j
  inputMask := fun _ _ _ => True
  write := fun _ _ j => TileShape.linearIndex _ j
  outputMask := fun _ _ _ => True
  scratchWrite := fun _ _ j => TileShape.linearIndex _ j
  scratchMask := fun _ _ _ => True
  schedule := fun _ => []
  encode := id
  observe := fun _ _ => id

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => True ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

def witnessVals : (io Carrier).Inputs := by
  intro i
  have hi : i=(0 : Fin 1) := Fin.eq_zero i
  subst i
  exact fun _ => .inl negZero16

def witnessState : State Carrier where
  mem := fun _ _ => Cell.mk .bf16 (.inl negZero16 : Carrier)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat := if region ∈ (io Carrier).buffers then 196608 else 0

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    change TileIndex [196608] at j
    change TileShape.linearIndex [196608] j < witnessBounds "input0"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    simpa [witnessBounds,io] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [98304] at j
    change TileShape.linearIndex [98304] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    have bound : witnessBounds "out"=196608 := by simp [witnessBounds,io]
    rw [bound]
    have hi := j.1.isLt
    omega
  · intro k j active
    fin_cases k
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j < witnessBounds "vcat_8"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vcat_8"=196608 := by simp [witnessBounds,io]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j < witnessBounds "candidate_vslice_backward"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "candidate_vslice_backward"=196608 := by simp [witnessBounds,io]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j < witnessBounds "candidate_vslice_backward_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "candidate_vslice_backward_1"=196608 := by simp [witnessBounds,io]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j < witnessBounds "candidate_vadd_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "candidate_vadd_2"=196608 := by simp [witnessBounds,io]
      rw [bound]
      have hi := j.1.isLt
      omega

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  rfl

theorem original_output_of_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) (originalSource 98304).surfaceBody initial = some final)
    (input : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl negZero16) :
    final.mem "out" 0 = Cell.mk .bf16 (.inl negZero16 : Carrier) := by
  have same := Option.some.inj ((originalExecution rest 98304 initial).property.symm.trans executed)
  rw [←same,original_at_zero rest 98304 (by decide) initial,input,cast_same]

theorem candidate_output_of_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) (candidateSource 98304).surfaceBody initial = some final)
    (input : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl negZero16) :
    final.mem "out" 0 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
  have same := Option.some.inj ((candidateExecution rest 98304 initial).property.symm.trans executed)
  rw [←same]
  exact candidate_at_zero rest 98304 (by decide) initial input

theorem output_distinct : Cell.mk .bf16 (.inl negZero16 : Carrier) ≠ Cell.mk .bf16 (.inl zero16 : Carrier) := by
  intro equal
  have words := congrArg (fun c => Cell.read .bf16 c) equal
  simp only [Cell.read_same] at words
  have bits := congrArg (fun c : Carrier => match c with | .inl x => x.bits.toNat | .inr _ => 0) words
  have different : negZero16.bits.toNat ≠ zero16.bits.toNat := by decide +kernel
  exact different bits

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_safe rest 98304 (by decide) witnessBounds (by simp [witnessBounds,io]) (by simp [witnessBounds,io]) (by simp [witnessBounds,io]) _
  · exact candidate_safe rest 98304 (by decide) witnessBounds (by simp [witnessBounds,io])
      (by simp [witnessBounds,io]) (by simp [witnessBounds,io])
      (by simp [witnessBounds,io]) (by simp [witnessBounds,io]) _

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState = some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState = some right ∧
    left.mem "out" 0 = Cell.mk .bf16 (.inl negZero16 : Carrier) ∧
    right.mem "out" 0 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left,leftRun⟩ : ∃ final, run (model rest) (originalSource 98304).surfaceBody seed = some final :=
    ⟨_,(originalExecution rest 98304 seed).property⟩
  obtain ⟨right,rightRun⟩ : ∃ final, run (model rest) (candidateSource 98304).surfaceBody seed = some final :=
    ⟨_,(candidateExecution rest 98304 seed).property⟩
  have input : ∀ k, Cell.read .bf16 (seed.mem "input0" k)=.inl negZero16 := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left,right,?_,?_,original_output_of_run rest seed left leftRun input,
    candidate_output_of_run rest seed right rightRun input⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using leftRun
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using rightRun

#axiomsClean output_distinct
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean original_output_of_run
#axiomsClean candidate_output_of_run
#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph.Observation
open VeriTile Triton FP.Structural
noncomputable section

abbrev Cells {α : Type} (io : ProgramIO α α) :=
  (o : Fin io.outputs.length) → TileIndex io.outputs[o].shape → Option (Cell α)

def observe {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p : ProgramIO.GuardedProgram io allowed domain) (vals : io.Inputs) (initial : State α) :
    Option (Cells io) := by
  classical
  exact (runSchedule p.jobs initial).map fun final o j =>
    if io.outputMask o vals j then some (mapCell id (final.mem io.outputs[o].buf (io.write o vals j))) else none

theorem of_equivalent {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p q : ProgramIO.GuardedProgram io allowed domain)
    (equivalent : ProgramIO.GuardedProgram.Equivalent p q)
    (vals : io.Inputs) (permitted : allowed vals) (bounds : RegionName → Nat)
    (bounded : io.InBounds bounds vals) (initial : State α) (inputs : io.InputCells vals initial) :
    observe p vals initial = observe q vals initial := by
  obtain ⟨_,_,left,right,hl,hr,outputs,_,_⟩ := equivalent vals permitted bounds bounded initial inputs
  have hleft : runSchedule p.jobs initial = some left := by
    simpa [ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO] using hl
  have hright : runSchedule q.jobs initial = some right := by
    simpa [ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO] using hr
  simp only [observe,hleft,hright,Option.map_some]
  congr 1
  funext o j
  by_cases active : io.outputMask o vals j
  · simp only [if_pos active]
    exact congrArg some (outputs o j active)
  · simp only [if_neg active]

open scoped VeriTile.Spec
/-- Every complete guarded program derivation preserves its actual observed
partial execution. A syntax edge has equal complete implementation context;
structural/numerical edges carry the full independently checked IO judgment. -/
theorem of_equiv {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p q : ProgramIO.GuardedProgram io allowed domain) (R : Spec.Assumptions FP.GuardedFragment)
    (equivalent : p ≡[R] q) (vals : io.Inputs) (permitted : allowed vals)
    (bounds : RegionName → Nat) (bounded : io.InBounds bounds vals)
    (initial : State α) (inputs : io.InputCells vals initial) :
    observe p vals initial = observe q vals initial := by
  have derivation := equivalent.derivation
  change Spec.ProgramDerivation (fun p q => ProgramIO.GuardedProgram.Equivalent p q) R p q at derivation
  clear equivalent
  induction derivation with
  | refl p => rfl
  | «syntax» signature context proof =>
    change _ = _ at context
    subst_vars
    rfl
  | structural signature proof => exact of_equivalent _ _ proof vals permitted bounds bounded initial inputs
  | numerical signature proof => exact of_equivalent _ _ proof.2.2 vals permitted bounds bounded initial inputs
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second

#axiomsClean of_equivalent
#axiomsClean of_equiv
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph.Observation

namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

/-- The unrestricted BF16 input domain includes negative zero. The original
copies it, while the candidate adds it to the positive-zero padding. The strict
nearest-even BF16 addition gives positive zero. This refutes bit-observed
source equality, with both complete programs safe and successfully executed. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := Observation.of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨trivial,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change Observation.observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    Observation.observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [Observation.observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨0,by decide⟩ : Fin 98304),PUnit.unit)
  simp only [io,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.SourceGraph
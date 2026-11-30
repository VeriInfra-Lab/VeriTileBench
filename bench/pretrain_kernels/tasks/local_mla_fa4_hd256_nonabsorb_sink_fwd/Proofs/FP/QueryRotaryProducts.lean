import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalRotaryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original40Words
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryStages

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionModel projectionRest)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 15500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace QueryEvenProduct

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r40", "vmm_1", "vmul_12"⟩
def candidateLayout : Layout := ⟨"r37", "candidate_vmm_1", "candidate_vmul_12"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr := layout.source
  let vmul_11_ptr := layout.result
  muon_register_template [
    "r38_value" => layout.stem ++ "_value",
    "r38_z" => layout.stem ++ "_z"]
  (triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(vmm_1_ptr) + ((((r38_z / $(32768)) % $(2)) * $(262144)) + (((r38_z / $(32)) % $(128)) * $(2048)) + (((r38_z / $(4096)) % $(8)) * $(256)) + ((r38_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r38_value = r38_value.to(tl.bfloat16)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(vmul_11_ptr) + r38_z, r38_value)
  })

def run (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // FP.Structural.run (projectionModel rest) (code layout rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safe (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b layout.source) (fit : rows≤65536) (out : rows≤b layout.result) :
    Safety.traceSafeList (projectionModel rest) b (code layout rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠layout.result ∨ rows ≤ i) :
    (run layout rest rows s).val.mem r i=s.mem r i := by
  simp only [run]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows layout.result _ _ r i outside

#axiomsClean safe
#axiomsClean frame

theorem words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 524288 (fun a => bf (headLane Bool.true (decide (a%256=0))))) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192<524288 := by omega
  have unused : ¬ ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192)%256=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192)%256=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals (projectionRest rest) _).2.2.1]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32))=_
  rw [upstream_values.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 213).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 196).take 5 := rfl

#axiomsClean candidate_source

end QueryEvenProduct

namespace QueryOddProduct

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r41", "vmm_1", "vmul_13"⟩
def candidateLayout : Layout := ⟨"r38", "candidate_vmm_1", "candidate_vmul_13"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr := layout.source
  let vmul_12_ptr := layout.result
  muon_register_template [
    "r39_value" => layout.stem ++ "_value",
    "r39_z" => layout.stem ++ "_z"]
  (triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(vmm_1_ptr) + ((((r39_z / $(32768)) % $(2)) * $(262144)) + (((r39_z / $(32)) % $(128)) * $(2048)) + (((r39_z / $(4096)) % $(8)) * $(256)) + ((r39_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r39_value = r39_value.to(tl.bfloat16)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(vmul_12_ptr) + r39_z, r39_value)
  })

def run (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // FP.Structural.run (projectionModel rest) (code layout rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safe (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b layout.source) (fit : rows≤65536) (out : rows≤b layout.result) :
    Safety.traceSafeList (projectionModel rest) b (code layout rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠layout.result ∨ rows ≤ i) :
    (run layout rest rows s).val.mem r i=s.mem r i := by
  simp only [run]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows layout.result _ _ r i outside

#axiomsClean safe
#axiomsClean frame

theorem words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 524288 (fun a => bf (headLane Bool.true (decide (a%256=0))))) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193<524288 := by omega
  have unused : ¬ ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193)%256=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193)%256=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals (projectionRest rest) _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 218).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 201).take 5 := rfl

#axiomsClean candidate_source

end QueryOddProduct

namespace QueryDifference

structure Layout where
  stem : String
  source : RegionName
  auxiliary : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r42", "vmul_12", "vmul_13", "vsub"⟩
def candidateLayout : Layout := ⟨"r39", "candidate_vmul_12", "candidate_vmul_13", "candidate_vsub"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmul_11_ptr := layout.source
  let vmul_12_ptr := layout.auxiliary
  let vsub_ptr := layout.result
  muon_register_template [
    "r40_value" => layout.stem ++ "_value",
    "r40_z" => layout.stem ++ "_z"]
  (triton {
    r40_z = tl.arange($(rows))
    r40_value = (tl.load($(vmul_11_ptr) + ((((r40_z / $(32768)) % $(2)) * $(32768)) + (((r40_z / $(4096)) % $(8)) * $(4096)) + (((r40_z / $(32)) % $(128)) * $(32)) + (r40_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_12_ptr) + ((((r40_z / $(32768)) % $(2)) * $(32768)) + (((r40_z / $(4096)) % $(8)) * $(4096)) + (((r40_z / $(32)) % $(128)) * $(32)) + (r40_z % $(32))), dtype=tl.bfloat16))
    r40_value = r40_value.to(tl.bfloat16)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(vsub_ptr) + r40_z, r40_value)
  })

def run (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // FP.Structural.run (model rest) (code layout rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 65536≤b layout.source) (read1 : 65536≤b layout.auxiliary) (fit : rows≤65536) (out : rows≤b layout.result) :
    Safety.traceSafeList (model rest) b (code layout rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,FP.Structural.run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠layout.result ∨ rows ≤ i) :
    (run layout rest rows s).val.mem r i=s.mem r i := by
  simp only [run]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows layout.result _ _ r i outside

#axiomsClean safe
#axiomsClean frame

theorem words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 65536 (fun a => bf plus16))
    (in1 : MemoryAs s layout.auxiliary 65536 (fun a => bf plus16)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*32768+i/4096%8*4096+i/32%128*32+i%32<65536 := by omega
  rw [in0 _ addr,read_bf,in1 _ addr,read_bf]
  change bf (FP.sub .ieeeValue plus16 plus16)=_
  rw [strict_zero.2.2.2.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 223).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 206).take 5 := rfl

#axiomsClean candidate_source

end QueryDifference

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryStages

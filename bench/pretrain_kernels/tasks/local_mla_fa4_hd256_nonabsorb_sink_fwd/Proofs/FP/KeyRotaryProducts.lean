import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original45Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original46Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original47Words
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryStages

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 15500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace KeyEvenProduct

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r47", "vmm_2", "vmul_16"⟩
def candidateLayout : Layout := ⟨"r44", "candidate_vmm_2", "candidate_vmul_16"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr := layout.source
  let vmul_15_ptr := layout.result
  muon_register_template [
    "r45_value" => layout.stem ++ "_value",
    "r45_z" => layout.stem ++ "_z"]
  (triton {
    r45_z = tl.arange($(rows))
    r45_value = (tl.load($(vmm_2_ptr) + ((((r45_z / $(4096)) % $(2)) * $(40960)) + (((r45_z / $(32)) % $(128)) * $(320)) + ((r45_z % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r45_value = r45_value.to(tl.bfloat16)
    r45_value = tl.broadcast_to(r45_value, [$(rows)])
    tl.store($(vmul_15_ptr) + r45_z, r45_value)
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
    (read0 : 81920≤b layout.source) (fit : rows≤8192) (out : rows≤b layout.result) :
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

theorem frame (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠layout.result ∨ rows ≤ i) :
    (run layout rest rows s).val.mem r i=s.mem r i := by
  simp only [run]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows layout.result _ _ r i outside

#axiomsClean safe
#axiomsClean frame

theorem words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8192)
    (in0 : MemoryAs s layout.source 81920 (fun a => bf (initialLatent (decide (a%320<256))))) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/4096%2*40960+i/32%128*320+i%32*2+256<81920 := by omega
  have unused : ¬ ((i/4096%2*40960+i/32%128*320+i%32*2+256)%320<256) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/4096%2*40960+i/32%128*320+i%32*2+256)%320<256)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals rest _).2.2.1]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32))=_
  rw [upstream_values.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 8192).surfaceBody =
      (Kernels.original.surfaceBody.drop 248).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 8192).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 231).take 5 := rfl

#axiomsClean candidate_source

end KeyEvenProduct

namespace KeyOddProduct

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r48", "vmm_2", "vmul_17"⟩
def candidateLayout : Layout := ⟨"r45", "candidate_vmm_2", "candidate_vmul_17"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr := layout.source
  let vmul_16_ptr := layout.result
  muon_register_template [
    "r46_value" => layout.stem ++ "_value",
    "r46_z" => layout.stem ++ "_z"]
  (triton {
    r46_z = tl.arange($(rows))
    r46_value = (tl.load($(vmm_2_ptr) + ((((r46_z / $(4096)) % $(2)) * $(40960)) + (((r46_z / $(32)) % $(128)) * $(320)) + ((r46_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r46_value = r46_value.to(tl.bfloat16)
    r46_value = tl.broadcast_to(r46_value, [$(rows)])
    tl.store($(vmul_16_ptr) + r46_z, r46_value)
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
    (read0 : 81920≤b layout.source) (fit : rows≤8192) (out : rows≤b layout.result) :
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

theorem frame (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠layout.result ∨ rows ≤ i) :
    (run layout rest rows s).val.mem r i=s.mem r i := by
  simp only [run]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows layout.result _ _ r i outside

#axiomsClean safe
#axiomsClean frame

theorem words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8192)
    (in0 : MemoryAs s layout.source 81920 (fun a => bf (initialLatent (decide (a%320<256))))) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/4096%2*40960+i/32%128*320+i%32*2+257<81920 := by omega
  have unused : ¬ ((i/4096%2*40960+i/32%128*320+i%32*2+257)%320<256) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/4096%2*40960+i/32%128*320+i%32*2+257)%320<256)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean words

theorem original_source :
    (code originalLayout 8192).surfaceBody =
      (Kernels.original.surfaceBody.drop 253).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 8192).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 236).take 5 := rfl

#axiomsClean candidate_source

end KeyOddProduct

namespace KeyDifference

structure Layout where
  stem : String
  source : RegionName
  auxiliary : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r49", "vmul_16", "vmul_17", "vsub_1"⟩
def candidateLayout : Layout := ⟨"r46", "candidate_vmul_16", "candidate_vmul_17", "candidate_vsub_1"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmul_15_ptr := layout.source
  let vmul_16_ptr := layout.auxiliary
  let vsub_1_ptr := layout.result
  muon_register_template [
    "r47_value" => layout.stem ++ "_value",
    "r47_z" => layout.stem ++ "_z"]
  (triton {
    r47_z = tl.arange($(rows))
    r47_value = (tl.load($(vmul_15_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_16_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16))
    r47_value = r47_value.to(tl.bfloat16)
    r47_value = tl.broadcast_to(r47_value, [$(rows)])
    tl.store($(vsub_1_ptr) + r47_z, r47_value)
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
    (read0 : 8192≤b layout.source) (read1 : 8192≤b layout.auxiliary) (fit : rows≤8192) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 8192)
    (in0 : MemoryAs s layout.source 8192 (fun a => bf plus16))
    (in1 : MemoryAs s layout.auxiliary 8192 (fun a => bf plus16)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/4096%2*4096+i/32%128*32+i%32<8192 := by omega
  rw [in0 _ addr,read_bf,in1 _ addr,read_bf]
  change bf (FP.sub .ieeeValue plus16 plus16)=_
  rw [strict_zero.2.2.2.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 8192).surfaceBody =
      (Kernels.original.surfaceBody.drop 258).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 8192).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 241).take 5 := rfl

#axiomsClean candidate_source

end KeyDifference

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryStages

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original48Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original49Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original50Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original51Words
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

namespace KeyEvenSumProduct

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r50", "vmm_2", "vmul_18"⟩
def candidateLayout : Layout := ⟨"r47", "candidate_vmm_2", "candidate_vmul_18"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr := layout.source
  let vmul_17_ptr := layout.result
  muon_register_template [
    "r48_value" => layout.stem ++ "_value",
    "r48_z" => layout.stem ++ "_z"]
  (triton {
    r48_z = tl.arange($(rows))
    r48_value = (tl.load($(vmm_2_ptr) + ((((r48_z / $(4096)) % $(2)) * $(40960)) + (((r48_z / $(32)) % $(128)) * $(320)) + ((r48_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r48_value = r48_value.to(tl.bfloat16)
    r48_value = tl.broadcast_to(r48_value, [$(rows)])
    tl.store($(vmul_17_ptr) + r48_z, r48_value)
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
  rw [(mapped_literals rest _).2.2.1]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32))=_
  rw [upstream_values.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 8192).surfaceBody =
      (Kernels.original.surfaceBody.drop 263).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 8192).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 246).take 5 := rfl

#axiomsClean candidate_source

end KeyEvenSumProduct

namespace KeyOddSumProduct

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r51", "vmm_2", "vmul_19"⟩
def candidateLayout : Layout := ⟨"r48", "candidate_vmm_2", "candidate_vmul_19"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr := layout.source
  let vmul_18_ptr := layout.result
  muon_register_template [
    "r49_value" => layout.stem ++ "_value",
    "r49_z" => layout.stem ++ "_z"]
  (triton {
    r49_z = tl.arange($(rows))
    r49_value = (tl.load($(vmm_2_ptr) + ((((r49_z / $(4096)) % $(2)) * $(40960)) + (((r49_z / $(32)) % $(128)) * $(320)) + ((r49_z % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r49_value = r49_value.to(tl.bfloat16)
    r49_value = tl.broadcast_to(r49_value, [$(rows)])
    tl.store($(vmul_18_ptr) + r49_z, r49_value)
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
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean words

theorem original_source :
    (code originalLayout 8192).surfaceBody =
      (Kernels.original.surfaceBody.drop 268).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 8192).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 251).take 5 := rfl

#axiomsClean candidate_source

end KeyOddSumProduct

namespace KeySum

structure Layout where
  stem : String
  source : RegionName
  auxiliary : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r52", "vmul_18", "vmul_19", "vadd_5"⟩
def candidateLayout : Layout := ⟨"r49", "candidate_vmul_18", "candidate_vmul_19", "candidate_vadd_5"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmul_17_ptr := layout.source
  let vmul_18_ptr := layout.auxiliary
  let vadd_5_ptr := layout.result
  muon_register_template [
    "r50_value" => layout.stem ++ "_value",
    "r50_z" => layout.stem ++ "_z"]
  (triton {
    r50_z = tl.arange($(rows))
    r50_value = (tl.load($(vmul_17_ptr) + ((((r50_z / $(4096)) % $(2)) * $(4096)) + (((r50_z / $(32)) % $(128)) * $(32)) + (r50_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_18_ptr) + ((((r50_z / $(4096)) % $(2)) * $(4096)) + (((r50_z / $(32)) % $(128)) * $(32)) + (r50_z % $(32))), dtype=tl.bfloat16))
    r50_value = r50_value.to(tl.bfloat16)
    r50_value = tl.broadcast_to(r50_value, [$(rows)])
    tl.store($(vadd_5_ptr) + r50_z, r50_value)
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
  change bf (FP.add .ieeeValue plus16 plus16)=_
  rw [strict_zero.2.2.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 8192).surfaceBody =
      (Kernels.original.surfaceBody.drop 273).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 8192).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 256).take 5 := rfl

#axiomsClean candidate_source

end KeySum

namespace KeyConcat

structure Layout where
  stem : String
  source : RegionName
  auxiliary : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r53", "vsub_1", "vadd_5", "vcat_1"⟩
def candidateLayout : Layout := ⟨"r50", "candidate_vsub_1", "candidate_vadd_5", "candidate_vcat_1"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vsub_1_ptr := layout.source
  let vadd_5_ptr := layout.auxiliary
  let vcat_1_ptr := layout.result
  muon_register_template [
    "r51_value" => layout.stem ++ "_value",
    "r51_z" => layout.stem ++ "_z"]
  (triton {
    r51_z = tl.arange($(rows))
    r51_value = tl.where((r51_z % $(64)) < $(32), tl.load($(vsub_1_ptr) + ((((r51_z / $(8192)) % $(2)) * $(4096)) + (((r51_z / $(64)) % $(128)) * $(32)) + (((r51_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_5_ptr) + ((((r51_z / $(8192)) % $(2)) * $(4096)) + (((r51_z / $(64)) % $(128)) * $(32)) + (((r51_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r51_value = r51_value.to(tl.bfloat16)
    r51_value = tl.broadcast_to(r51_value, [$(rows)])
    tl.store($(vcat_1_ptr) + r51_z, r51_value)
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
    (read0 : 8192≤b layout.source) (read1 : 8192≤b layout.auxiliary) (fit : rows≤16384) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 16384)
    (in0 : MemoryAs s layout.source 8192 (fun a => bf plus16))
    (in1 : MemoryAs s layout.auxiliary 8192 (fun a => bf plus16)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf plus16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have lo : i/8192%2*4096+i/64%128*32+i%32<8192 := by omega
  have hi : i/8192%2*4096+i/64%128*32+(i%64-32)%32<8192 := by omega
  split
  · rw [in0 _ lo,read_bf]
    rfl
  · rw [in1 _ hi,read_bf]
    rfl

#axiomsClean words

theorem original_source :
    (code originalLayout 16384).surfaceBody =
      (Kernels.original.surfaceBody.drop 278).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 16384).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 261).take 5 := rfl

#axiomsClean candidate_source

end KeyConcat

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryStages

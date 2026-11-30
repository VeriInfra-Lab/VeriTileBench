import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original19Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original20Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original21Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original22Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original23Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original24Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original25Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original26Words
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.QueryNormalization

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Widen

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r21","vmm","vto_copy_18"⟩
def candidateLayout : Layout := ⟨"r19","candidate_vmm","candidate_vto_copy_18"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmm_ptr := layout.source
  let vto_copy_16_ptr := layout.result
  muon_register_template [
    "r19_value" => layout.stem ++ "_value",
    "r19_z" => layout.stem ++ "_z"]
  (triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.load($(vmm_ptr) + ((((r19_z / $(32768)) % $(2)) * $(32768)) + (((r19_z / $(256)) % $(128)) * $(256)) + (r19_z % $(256))), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vto_copy_16_ptr) + r19_z, r19_value)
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
    (read0 : 65536≤b layout.source) (fit : rows≤65536) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 65536 (fun a => bf sixteen16)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp sixteen32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in0 _ bound0,read_bf]
  change fp (FP.cast .fp32 .ieeeValue sixteen16)=_
  rw [upstream_values.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 107).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 98).take 5 := rfl

#axiomsClean candidate_source

end Widen

namespace Square

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r22","vto_copy_18","vpow_1"⟩
def candidateLayout : Layout := ⟨"r20","candidate_vto_copy_18","candidate_vpow_1"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr := layout.source
  let vpow_1_ptr := layout.result
  muon_register_template [
    "r20_value" => layout.stem ++ "_value",
    "r20_z" => layout.stem ++ "_z"]
  (triton {
    r20_z = tl.arange($(rows))
    r20_value = ((tl.load($(vto_copy_16_ptr) + ((((r20_z / $(32768)) % $(2)) * $(32768)) + (((r20_z / $(256)) % $(128)) * $(256)) + (r20_z % $(256))), dtype=tl.float32)) * (tl.load($(vto_copy_16_ptr) + ((((r20_z / $(32768)) % $(2)) * $(32768)) + (((r20_z / $(256)) % $(128)) * $(256)) + (r20_z % $(256))), dtype=tl.float32)))
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vpow_1_ptr) + r20_z, r20_value)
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
    (read0 : 65536≤b layout.source) (fit : rows≤65536) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 65536 (fun a => fp sixteen32)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp square32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in0 _ bound0,read_fp]
  change fp (FP.mul .ieeeValue sixteen32 sixteen32)=_
  rw [upstream_values.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 112).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 103).take 5 := rfl

#axiomsClean candidate_source

end Square

namespace Mean

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r23","vpow_1","vmean"⟩
def candidateLayout : Layout := ⟨"r21","candidate_vpow_1","candidate_vmean"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vpow_1_ptr := layout.source
  let vmean_ptr := layout.result
  muon_register_template [
    "r21_lane" => layout.stem ++ "_lane",
    "r21_value" => layout.stem ++ "_value",
    "r21_z" => layout.stem ++ "_z"]
  (triton {
    r21_z = tl.arange($(rows))
    r21_lane = tl.arange($(256))
    r21_value = (tl.sum(tl.load($(vpow_1_ptr) + ((((r21_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r21_z[:, None] % $(128)) * $(256)) + r21_lane[None, :]), dtype=tl.float32), axis=1) / 256.0)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vmean_ptr) + r21_z, r21_value)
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
    (read0 : 65536≤b layout.source) (fit : rows≤256) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 256)
    (in0 : MemoryAs s layout.source 65536 (fun a => fp square32)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp square32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rw [(mapped_literals rest _).2.2.2.2.2.1]
  let row : Fin rows := ⟨i,inside⟩
  let xs : Values Word .real [rows,256] := fun t =>
    (s.mem layout.source (t.1.val/128%2*32768+t.1.val%128*256+t.2.1.val)).read .real
  have values (lane : Fin 256) : xs (row,lane,PUnit.unit)=store32 square32 := by
    have hl := lane.isLt
    change (s.mem layout.source (i/128%2*32768+i%128*256+lane.val)).read .real=_
    rw [in0 _ (by omega),read_fp]
  have sum : (model rest).reduceSum (some .fp32) 1 Bool.false xs (row,PUnit.unit)=store32 squareTotal := by
    change store32 ((List.finRange 256).foldl (fun a l =>
      FP.add .ieeeValue a (xs (row,l,PUnit.unit)).f32) zero32)=_
    simp only [values,store32,VeriTile.Triton.FP.ChunkedLM.fold_constant,List.length_finRange]
    exact congrArg store32 square_sum
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).binary (some .fp32) .real .div
      ((model rest).reduceSum (some .fp32) 1 Bool.false xs (row,PUnit.unit)) (store32 square32)))=_
  rw [sum]
  change fp (FP.div .ieeeValue squareTotal square32)=_
  exact congrArg fp upstream_values.2.2.2.2.2.2.2

#axiomsClean words

theorem original_source :
    (code originalLayout 256).surfaceBody =
      (Kernels.original.surfaceBody.drop 117).take 6 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 256).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 108).take 6 := rfl

#axiomsClean candidate_source

end Mean

namespace AddEpsilon

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r24","vmean","vadd_2"⟩
def candidateLayout : Layout := ⟨"r22","candidate_vmean","candidate_vadd_2"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmean_ptr := layout.source
  let vadd_2_ptr := layout.result
  muon_register_template [
    "r22_value" => layout.stem ++ "_value",
    "r22_z" => layout.stem ++ "_z"]
  (triton {
    r22_z = tl.arange($(rows))
    r22_value = (tl.load($(vmean_ptr) + ((((r22_z / $(128)) % $(2)) * $(128)) + (r22_z % $(128))), dtype=tl.float32) + 0.000001)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vadd_2_ptr) + r22_z, r22_value)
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
    (read0 : 256≤b layout.source) (fit : rows≤256) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 256)
    (in0 : MemoryAs s layout.source 256 (fun a => fp square32)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp square32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/128%2*128+i%128<256 := by omega
  rw [in0 _ bound0,read_fp]
  rw [(mapped_literals rest _).2.2.2.2.2.2.1]
  change fp (FP.add .ieeeValue square32 normEpsilon)=_
  rw [upstream_values.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 256).surfaceBody =
      (Kernels.original.surfaceBody.drop 123).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 256).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 114).take 5 := rfl

#axiomsClean candidate_source

end AddEpsilon

namespace ReciprocalRoot

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r25","vadd_2","vrsqrt"⟩
def candidateLayout : Layout := ⟨"r23","candidate_vadd_2","candidate_vrsqrt"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vadd_2_ptr := layout.source
  let vrsqrt_ptr := layout.result
  muon_register_template [
    "r23_value" => layout.stem ++ "_value",
    "r23_z" => layout.stem ++ "_z"]
  (triton {
    r23_z = tl.arange($(rows))
    r23_value = tl.rsqrt(tl.load($(vadd_2_ptr) + ((((r23_z / $(128)) % $(2)) * $(128)) + (r23_z % $(128))), dtype=tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(vrsqrt_ptr) + r23_z, r23_value)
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
    (read0 : 256≤b layout.source) (fit : rows≤256) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 256)
    (in0 : MemoryAs s layout.source 256 (fun a => fp square32)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp inverse16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/128%2*128+i%128<256 := by omega
  rw [in0 _ bound0,read_fp]
  rw [model_rsqrt]
  rfl

#axiomsClean words

theorem original_source :
    (code originalLayout 256).surfaceBody =
      (Kernels.original.surfaceBody.drop 128).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 256).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 119).take 5 := rfl

#axiomsClean candidate_source

end ReciprocalRoot

namespace Normalize

structure Layout where
  stem : String
  source : RegionName
  auxiliary : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r26","vto_copy_18","vrsqrt","vmul_8"⟩
def candidateLayout : Layout := ⟨"r24","candidate_vto_copy_18","candidate_vrsqrt","candidate_vmul_8"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr := layout.source
  let vrsqrt_ptr := layout.auxiliary
  let vmul_7_ptr := layout.result
  muon_register_template [
    "r24_value" => layout.stem ++ "_value",
    "r24_z" => layout.stem ++ "_z"]
  (triton {
    r24_z = tl.arange($(rows))
    r24_value = (tl.load($(vto_copy_16_ptr) + ((((r24_z / $(32768)) % $(2)) * $(32768)) + (((r24_z / $(256)) % $(128)) * $(256)) + (r24_z % $(256))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r24_z / $(32768)) % $(2)) * $(128)) + ((r24_z / $(256)) % $(128))), dtype=tl.float32))
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(vmul_7_ptr) + r24_z, r24_value)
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
    (read0 : 65536≤b layout.source) (read1 : 256≤b layout.auxiliary) (fit : rows≤65536) (out : rows≤b layout.result) :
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
    (in0 : MemoryAs s layout.source 65536 (fun a => fp sixteen32))
    (in1 : MemoryAs s layout.auxiliary 256 (fun a => fp inverse16)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp one32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in0 _ bound0,read_fp]
  have bound1 : i/32768%2*128+i/256%128<256 := by omega
  rw [in1 _ bound1,read_fp]
  change fp (FP.mul .ieeeValue sixteen32 inverse16)=_
  rw [upstream_values.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 133).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 124).take 5 := rfl

#axiomsClean candidate_source

end Normalize

namespace Scale

structure Layout where
  stem : String
  source : RegionName
  auxiliary : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r27","vto_copy_1","vmul_8","vmul_9"⟩
def candidateLayout : Layout := ⟨"r25","candidate_vto_copy_1","candidate_vmul_8","candidate_vmul_9"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vto_copy_1_ptr := layout.source
  let vmul_7_ptr := layout.auxiliary
  let vmul_8_ptr := layout.result
  muon_register_template [
    "r25_value" => layout.stem ++ "_value",
    "r25_z" => layout.stem ++ "_z"]
  (triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.cast(tl.load($(vto_copy_1_ptr) + (r25_z % $(256)), dtype=tl.bfloat16), tl.float32) * tl.load($(vmul_7_ptr) + ((((r25_z / $(32768)) % $(2)) * $(32768)) + (((r25_z / $(256)) % $(128)) * $(256)) + (r25_z % $(256))), dtype=tl.float32))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(vmul_8_ptr) + r25_z, r25_value)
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
    (read0 : 256≤b layout.source) (read1 : 65536≤b layout.auxiliary) (fit : rows≤65536) (out : rows≤b layout.result) :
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
    (in0 : MemoryAs s layout.source 256 (fun a => bf one16))
    (in1 : MemoryAs s layout.auxiliary 65536 (fun a => fp one32)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => fp one32) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i%256<256 := by omega
  rw [in0 _ bound0,read_bf]
  have bound1 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in1 _ bound1,read_fp]
  have widen : (model rest).cast (some .fp32) .bf16 .real (store16 one16)=store32 one32 := by
    change store32 (FP.cast .fp32 .ieeeValue one16)=store32 one32
    exact congrArg store32 (show FP.cast .fp32 .ieeeValue one16=one32 by decide +kernel)
  rw [widen]
  change fp (FP.mul .ieeeValue one32 one32)=_
  rw [strict_zero.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 138).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 129).take 5 := rfl

#axiomsClean candidate_source

end Scale

namespace Narrow

structure Layout where
  stem : String
  source : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r28","vmul_9","vto_copy_19"⟩
def candidateLayout : Layout := ⟨"r26","candidate_vmul_9","candidate_vto_copy_19"⟩

def code (layout : Layout) (rows : Nat) : ComputeKernel :=
  let vmul_8_ptr := layout.source
  let vto_copy_17_ptr := layout.result
  muon_register_template [
    "r26_value" => layout.stem ++ "_value",
    "r26_z" => layout.stem ++ "_z"]
  (triton {
    r26_z = tl.arange($(rows))
    r26_value = tl.load($(vmul_8_ptr) + ((((r26_z / $(32768)) % $(2)) * $(32768)) + (((r26_z / $(256)) % $(128)) * $(256)) + (r26_z % $(256))), dtype=tl.float32)
    r26_value = r26_value.to(tl.bfloat16)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(vto_copy_17_ptr) + r26_z, r26_value)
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
    (read0 : 65536≤b layout.source) (fit : rows≤65536) (out : rows≤b layout.result) :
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
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s layout.source 65536 (fun a => fp one32)) :
    MemoryAs (run layout rest rows s).val layout.result rows (fun _ => bf one16) := by
  intro i inside
  simp only [run]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows layout.result _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in0 _ bound0,read_fp]
  change bf (FP.cast .bf16 .ieeeValue one32)=_
  rw [upstream_values.2.2.2.2.2.1]

#axiomsClean words

theorem original_source :
    (code originalLayout 65536).surfaceBody =
      (Kernels.original.surfaceBody.drop 143).take 5 := rfl

#axiomsClean original_source

theorem candidate_source :
    (code candidateLayout 65536).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 134).take 5 := rfl

#axiomsClean candidate_source

end Narrow

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.QueryNormalization

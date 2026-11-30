import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.OverflowRow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalLogitWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceLogits

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.AttentionPrefixFrame (keep)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Scale

def code (rows : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vmul_21_ptr : RegionName := "vmul_21"
  triton {
    r76_z = tl.arange($(rows))
    r76_value = (tl.load($(vbmm_ptr) + ((((r76_z / $(82944)) % $(8)) * $(82944)) + (((r76_z / $(288)) % $(288)) * $(288)) + (r76_z % $(288))), dtype=tl.bfloat16) * tl.cast(0.07216878364870322, tl.bfloat16))
    r76_value = r76_value.to(tl.bfloat16)
    r76_value = tl.broadcast_to(r76_value, [$(rows)])
    tl.store($(vmul_21_ptr) + r76_z, r76_value)
  }

theorem source :
    (code 663552).surfaceBody = ((Kernels.original.surfaceBody).drop 384).take 5 := by
  rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 663552≤b "vbmm") (fit : rows≤663552) (out : rows≤b "vmul_21") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_21" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_21" _ _ r i outside

#axiomsClean source
#axiomsClean safe
#axiomsClean evaluate

end Scale

namespace Mask

def code (rows : Nat) : ComputeKernel :=
  let vadd_6_ptr : RegionName := "vadd_6"
  let vmul_21_ptr : RegionName := "vmul_21"
  let vwhere_ptr : RegionName := "vwhere"
  triton {
    r77_z = tl.arange($(rows))
    r77_value = (tl.load($(vmul_21_ptr) + ((((r77_z / $(82944)) % $(8)) * $(82944)) + (((r77_z / $(288)) % $(288)) * $(288)) + (r77_z % $(288))), dtype=tl.bfloat16) + tl.load($(vwhere_ptr) + ((((r77_z / $(288)) % $(288)) * $(288)) + (r77_z % $(288))), dtype=tl.bfloat16))
    r77_value = r77_value.to(tl.bfloat16)
    r77_value = tl.broadcast_to(r77_value, [$(rows)])
    tl.store($(vadd_6_ptr) + r77_z, r77_value)
  }

theorem source :
    (code 663552).surfaceBody = ((Kernels.original.surfaceBody).drop 389).take 5 := by
  rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 663552≤b "vmul_21") (read1 : 82944≤b "vwhere") (fit : rows≤663552) (out : rows≤b "vadd_6") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_6" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vadd_6" _ _ r i outside

#axiomsClean source
#axiomsClean safe
#axiomsClean evaluate

end Mask

namespace Widen

def code (rows : Nat) : ComputeKernel :=
  let vadd_6_ptr : RegionName := "vadd_6"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  triton {
    r78_z = tl.arange($(rows))
    r78_value = tl.load($(vadd_6_ptr) + ((((r78_z / $(82944)) % $(8)) * $(82944)) + (((r78_z / $(288)) % $(288)) * $(288)) + (r78_z % $(288))), dtype=tl.bfloat16)
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(vto_copy_22_ptr) + r78_z, r78_value)
  }

theorem source :
    (code 663552).surfaceBody = ((Kernels.original.surfaceBody).drop 394).take 5 := by
  rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 663552≤b "vadd_6") (fit : rows≤663552) (out : rows≤b "vto_copy_22") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_22" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vto_copy_22" _ _ r i outside

#axiomsClean source
#axiomsClean safe
#axiomsClean evaluate

end Widen

namespace Softmax

def code (rows : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  triton {
    r79_z = tl.arange($(rows))
    r79_lane = tl.arange($(288))
    r79_row_values = tl.load($(vto_copy_22_ptr) + ((((r79_z[:, None] / $(82944)) % $(8)) * $(82944)) + (((r79_z[:, None] / $(288)) % $(288)) * $(288)) + (r79_lane[None, :] % $(288))), dtype=tl.float32)
    r79_maximum = tl.max(r79_row_values, axis=1, keep_dims=true)
    r79_weights = tl.exp(r79_row_values - r79_maximum)
    r79_total = tl.sum(r79_weights, axis=1)
    r79_maximum = tl.max(r79_row_values, axis=1)
    r79_value = tl.exp(tl.load($(vto_copy_22_ptr) + ((((r79_z / $(82944)) % $(8)) * $(82944)) + (((r79_z / $(288)) % $(288)) * $(288)) + (r79_z % $(288))), dtype=tl.float32) - r79_maximum) / r79_total
    r79_value = r79_value.to(tl.float32)
    r79_value = tl.broadcast_to(r79_value, [$(rows)])
    tl.store($(vsoftmax_ptr) + r79_z, r79_value)
  }

theorem source :
    (code 663552).surfaceBody = ((Kernels.original.surfaceBody).drop 399).take 11 := by
  rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 663552≤b "vto_copy_22") (fit : rows≤663552) (out : rows≤b "vsoftmax") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vsoftmax" _ _ r i outside

#axiomsClean source
#axiomsClean safe
#axiomsClean evaluate

end Softmax

private abbrev scoreAddress (i : Nat) :=
  i / 82944 % 8 * 82944 + i / 288 % 288 * 288 + i % 288

theorem scale (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 55296 < rows)
    (input : s.mem "vbmm" 55296 = bf positiveInf16) :
    (Scale.evaluate M rows s).val.mem "vmul_21" 55296 = bf positiveInf16 := by
  simp only [Scale.evaluate]
  rw [dense_at rows "vmul_21" _ _ 55296 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input, read_bf, (mapped_literals M _).2.2.2.2.2.2.2.1]
  exact congrArg bf attention_scores.2.2.1

theorem add_mask (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 55296 < rows)
    (input : s.mem "vmul_21" 55296 = bf positiveInf16)
    (mask : s.mem "vwhere" 55296 = bf FP.PermutePair.plus16 ∨ s.mem "vwhere" 55296 = bf FP.FA4MLA.mask16) :
    (Mask.evaluate M rows s).val.mem "vadd_6" 55296 = bf positiveInf16 := by
  simp only [Mask.evaluate]
  rw [dense_at rows "vadd_6" _ _ 55296 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change bf (FP.add .ieeeValue ((s.mem "vmul_21" 55296).read .bf16).bf
    ((s.mem "vwhere" 55296).read .bf16).bf) = _
  rcases mask with hit | miss
  · rw [input, hit, read_bf, read_bf]
    exact congrArg bf (inf_mask 0)
  · rw [input, miss, read_bf, read_bf]
    exact congrArg bf (inf_mask 1)

theorem widened_words (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 55296 + 288 ≤ rows) :
    ∀ i < 288, ∃ x, (Widen.evaluate M rows s).val.mem "vto_copy_22" (55296+i) = fp x := by
  intro i inside
  simp only [Widen.evaluate]
  rw [dense_at rows "vto_copy_22" _ _ (55296+i) (by omega)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  exact ⟨_, rfl⟩

theorem widened_peak (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 55296 < rows)
    (input : s.mem "vadd_6" 55296 = bf positiveInf16) :
    (Widen.evaluate M rows s).val.mem "vto_copy_22" 55296 = fp positiveInfinity := by
  simp only [Widen.evaluate]
  rw [dense_at rows "vto_copy_22" _ _ 55296 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change fp (FP.cast .fp32 .ieeeValue ((s.mem "vadd_6" 55296).read .bf16).bf) = _
  rw [input, read_bf]
  exact congrArg fp inf_widen

theorem softmax (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 55296 + 288 ≤ rows)
    (words : ∀ i < 288, ∃ x, s.mem "vto_copy_22" (55296 + i) = fp x)
    (peak : s.mem "vto_copy_22" 55296 = fp positiveInfinity) :
    ∀ i < 288, (Softmax.evaluate (witnessRest rest) rows s).val.mem "vsoftmax" (55296+i) = fp nan32 := by
  intro i inside
  let row : Fin rows := ⟨55296+i, by omega⟩
  let lane : Fin 288 := ⟨i, inside⟩
  let src : Values Word .real [rows,288] := fun t =>
    (s.mem "vto_copy_22" (t.1.val / 82944 % 8 * 82944 +
      t.1.val / 288 % 288 * 288 + t.2.1.val % 288)).read .real
  let logits (j : Fin 288) := ((s.mem "vto_copy_22" (55296+j.val)).read .real).f32
  have loads (j : Fin 288) : src (row, j, PUnit.unit) = store32 (logits j) := by
    have addr : (55296+i) / 82944 % 8 * 82944 +
        (55296+i) / 288 % 288 * 288 + j.val % 288 = 55296+j.val := by
      have laneFit := j.isLt
      omega
    obtain ⟨x, mem⟩ := words j.val j.isLt
    change (s.mem "vto_copy_22" ((55296+i) / 82944 % 8 * 82944 +
      (55296+i) / 288 % 288 * 288 + j.val % 288)).read .real = store32 (logits j)
    rw [addr]
    simp only [logits, mem, read_fp]
    rfl
  have overflow : logits 0 = positiveInfinity := by
    change ((s.mem "vto_copy_22" 55296).read .real).f32 = _
    rw [peak, read_fp]
    rfl
  simp only [Softmax.evaluate]
  rw [dense_at rows "vsoftmax" _ _ (55296+i) (by omega)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change Cell.mk .real (OverflowRow.softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "vto_copy_22" (scoreAddress (55296+i))).read .real)) = _
  have chosen : (s.mem "vto_copy_22" (scoreAddress (55296+i))).read .real = src (row, lane, PUnit.unit) := by
    dsimp only [scoreAddress, src, row, lane]
    rw [show (55296 + i) % 288 = i % 288 by omega]
  rw [chosen, loads lane, OverflowRow.softmax_row rest src row logits lane loads overflow]
  rfl

#axiomsClean scale
#axiomsClean add_mask
#axiomsClean widened_words
#axiomsClean widened_peak
#axiomsClean softmax


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceLogits

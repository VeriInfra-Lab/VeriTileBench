import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalLogitWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceLogits

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32 softmaxValue)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := ProjectionPrefix.bounds

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (run : Trace M limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code readonly s t run.ran).trans (data i inside)

namespace Scale

def code (rows : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vmul_21_ptr : RegionName := "vmul_21"
  triton {
    r75_z = tl.arange($(rows))
    r75_value = (tl.load($(vbmm_ptr) + ((((r75_z / $(16384)) % $(8)) * $(16384)) + (((r75_z / $(128)) % $(128)) * $(128)) + (r75_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.0625, tl.bfloat16))
    r75_value = r75_value.to(tl.bfloat16)
    r75_value = tl.broadcast_to(r75_value, [$(rows)])
    tl.store($(vmul_21_ptr) + r75_z, r75_value)
  }

theorem source :
    (code 131072).surfaceBody = ((Kernels.original.surfaceBody).drop 380).take 5 := by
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
    (read0 : 131072≤b "vbmm") (fit : rows≤131072) (out : rows≤b "vmul_21") :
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
    r76_z = tl.arange($(rows))
    r76_value = (tl.load($(vmul_21_ptr) + ((((r76_z / $(16384)) % $(8)) * $(16384)) + (((r76_z / $(128)) % $(128)) * $(128)) + (r76_z % $(128))), dtype=tl.bfloat16) + tl.load($(vwhere_ptr) + ((((r76_z / $(128)) % $(128)) * $(128)) + (r76_z % $(128))), dtype=tl.bfloat16))
    r76_value = r76_value.to(tl.bfloat16)
    r76_value = tl.broadcast_to(r76_value, [$(rows)])
    tl.store($(vadd_6_ptr) + r76_z, r76_value)
  }

theorem source :
    (code 131072).surfaceBody = ((Kernels.original.surfaceBody).drop 385).take 5 := by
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
    (read0 : 131072≤b "vmul_21") (read1 : 16384≤b "vwhere") (fit : rows≤131072) (out : rows≤b "vadd_6") :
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
    r77_z = tl.arange($(rows))
    r77_value = tl.load($(vadd_6_ptr) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.bfloat16)
    r77_value = r77_value.to(tl.float32)
    r77_value = tl.broadcast_to(r77_value, [$(rows)])
    tl.store($(vto_copy_22_ptr) + r77_z, r77_value)
  }

theorem source :
    (code 131072).surfaceBody = ((Kernels.original.surfaceBody).drop 390).take 5 := by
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
    (read0 : 131072≤b "vadd_6") (fit : rows≤131072) (out : rows≤b "vto_copy_22") :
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
    r78_z = tl.arange($(rows))
    r78_lane = tl.arange($(128))
    r78_row_values = tl.load($(vto_copy_22_ptr) + ((((r78_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r78_z[:, None] / $(128)) % $(128)) * $(128)) + (r78_lane[None, :] % $(128))), dtype=tl.float32)
    r78_maximum = tl.max(r78_row_values, axis=1, keep_dims=true)
    r78_weights = tl.exp(r78_row_values - r78_maximum)
    r78_total = tl.sum(r78_weights, axis=1)
    r78_maximum = tl.max(r78_row_values, axis=1)
    r78_value = tl.exp(tl.load($(vto_copy_22_ptr) + ((((r78_z / $(16384)) % $(8)) * $(16384)) + (((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.float32) - r78_maximum) / r78_total
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(vsoftmax_ptr) + r78_z, r78_value)
  }

theorem source :
    (code 131072).surfaceBody = ((Kernels.original.surfaceBody).drop 395).take 11 := by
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
    (read0 : 131072≤b "vto_copy_22") (fit : rows≤131072) (out : rows≤b "vsoftmax") :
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
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

theorem scale (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vbmm" 0 = bf positiveInf16) :
    (Scale.evaluate M rows s).val.mem "vmul_21" 0 = bf positiveInf16 := by
  simp only [Scale.evaluate]
  rw [dense_at rows "vmul_21" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input, read_bf, (mapped_literals M _).2.2.2.1]
  change bf (FP.mul .ieeeValue positiveInf16 (FP.cast .bf16 .ieeeValue inverse16)) = _
  rw [show FP.mul .ieeeValue positiveInf16 (FP.cast .bf16 .ieeeValue inverse16) =
    positiveInf16 by decide +kernel]

theorem add_mask (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vmul_21" 0 = bf positiveInf16)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    (Mask.evaluate M rows s).val.mem "vadd_6" 0 = bf positiveInf16 := by
  simp only [Mask.evaluate]
  rw [dense_at rows "vadd_6" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change bf (FP.add .ieeeValue ((s.mem "vmul_21" 0).read .bf16).bf
    ((s.mem "vwhere" 0).read .bf16).bf) = _
  rw [input, mask 0 (by decide), read_bf, read_bf]
  exact congrArg bf (inf_mask 0)

theorem widened_words (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows) :
    ∀ i < 128, ∃ x, (Widen.evaluate M rows s).val.mem "vto_copy_22" i = fp x := by
  intro i inside
  simp only [Widen.evaluate]
  rw [dense_at rows "vto_copy_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  exact ⟨_, rfl⟩

theorem widened_peak (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vadd_6" 0 = bf positiveInf16) :
    (Widen.evaluate M rows s).val.mem "vto_copy_22" 0 = fp positiveInfinity := by
  simp only [Widen.evaluate]
  rw [dense_at rows "vto_copy_22" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change fp (FP.cast .fp32 .ieeeValue ((s.mem "vadd_6" 0).read .bf16).bf) = _
  rw [input, read_bf]
  exact congrArg fp inf_widen

theorem softmax (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (words : ∀ i < 128, ∃ x, s.mem "vto_copy_22" i = fp x)
    (peak : s.mem "vto_copy_22" 0 = fp positiveInfinity) :
    MemoryAs (Softmax.evaluate (witnessRest rest) rows s).val "vsoftmax" 128 (fun _ => fp nan32) := by
  intro i inside
  let row : Fin rows := ⟨i, inside.trans_le fits⟩
  let lane : Fin 128 := ⟨i, inside⟩
  let src : Values Word .real [rows,128] := fun t =>
    (s.mem "vto_copy_22" (t.1.val / 16384 % 8 * 16384 +
      t.1.val / 128 % 128 * 128 + t.2.1.val % 128)).read .real
  let logits (j : Fin 128) := ((s.mem "vto_copy_22" j.val).read .real).f32
  have loads (j : Fin 128) : src (row, j, PUnit.unit) = store32 (logits j) := by
    have addr : i / 16384 % 8 * 16384 +
        i / 128 % 128 * 128 + j.val % 128 = j.val := by
      have laneFit := j.isLt
      omega
    obtain ⟨x, mem⟩ := words j.val j.isLt
    change (s.mem "vto_copy_22" (i / 16384 % 8 * 16384 +
      i / 128 % 128 * 128 + j.val % 128)).read .real = store32 (logits j)
    rw [addr]
    simp only [logits, mem, read_fp]
    rfl
  have overflow : logits 0 = positiveInfinity := by
    change ((s.mem "vto_copy_22" 0).read .real).f32 = _
    rw [peak, read_fp]
    rfl
  simp only [Softmax.evaluate]
  rw [dense_at rows "vsoftmax" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "vto_copy_22" (scoreAddress i)).read .real)) = _
  have chosen : (s.mem "vto_copy_22" (scoreAddress i)).read .real = src (row, lane, PUnit.unit) := rfl
  rw [chosen, loads lane, OverflowRow.softmax_row rest src row logits lane loads overflow]
  rfl

#axiomsClean scale
#axiomsClean add_mask
#axiomsClean widened_words
#axiomsClean widened_peak
#axiomsClean softmax


private theorem partition :
    ((Kernels.original.surfaceBody).drop 380).take 5 ++
      (((Kernels.original.surfaceBody).drop 385).take 5 ++
        (((Kernels.original.surfaceBody).drop 390).take 5 ++
          ((Kernels.original.surfaceBody).drop 395).take 11)) =
      ((Kernels.original.surfaceBody).drop 380).take 26 := by
  rfl

attribute [local irreducible] Scale.evaluate Mask.evaluate Widen.evaluate Softmax.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (score : s.mem "vbmm" 0 = bf positiveInf16)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (model (witnessRest rest)) limits ((Kernels.original.surfaceBody).drop 380 |>.take 26) s t ∧
      MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  let m := witnessRest rest
  let a := (Scale.evaluate m 131072 s).val
  let b := (Mask.evaluate m 131072 a).val
  let c := (Widen.evaluate m 131072 b).val
  let t := (Softmax.evaluate m 131072 c).val
  have runA := pin
    (show Trace (model m) limits (Scale.code 131072).surfaceBody s a from
      ⟨(Scale.evaluate m 131072 s).property, Scale.safe m 131072 s limits (by decide +kernel)
        (by decide) (by decide +kernel)⟩) (Scale.source)
  have runB := pin
    (show Trace (model m) limits (Mask.code 131072).surfaceBody a b from
      ⟨(Mask.evaluate m 131072 a).property, Mask.safe m 131072 a limits (by decide +kernel)
        (by decide +kernel) (by decide) (by decide +kernel)⟩) (Mask.source)
  have runC := pin
    (show Trace (model m) limits (Widen.code 131072).surfaceBody b c from
      ⟨(Widen.evaluate m 131072 b).property, Widen.safe m 131072 b limits (by decide +kernel)
        (by decide) (by decide +kernel)⟩) (Widen.source)
  have runT := pin
    (show Trace (model m) limits (Softmax.code 131072).surfaceBody c t from
      ⟨(Softmax.evaluate m 131072 c).property, Softmax.safe m 131072 c limits (by decide +kernel)
        (by decide) (by decide +kernel)⟩) (Softmax.source)
  have infA := scale m 131072 s (by decide) score
  have maskA := keep runA (by decide +kernel) mask
  have infB := add_mask m 131072 a (by decide) infA maskA
  have floatC := widened_words m 131072 b (by decide)
  have peakC := widened_peak m 131072 b (by decide) infB
  have observed := softmax rest 131072 c (by decide) floatC peakC
  exact ⟨t, pin (runA.concat (runB.concat (runC.concat runT))) partition, observed⟩

#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceLogits

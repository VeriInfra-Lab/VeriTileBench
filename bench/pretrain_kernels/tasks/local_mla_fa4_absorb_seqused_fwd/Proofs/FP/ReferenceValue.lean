import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original62OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceValue

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := BufferBounds.bounds

namespace Convert

def code (rows : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  triton {
    r80_z = tl.arange($(rows))
    r80_value = tl.load($(vsoftmax_ptr) + ((((r80_z / $(82944)) % $(8)) * $(82944)) + (((r80_z / $(288)) % $(288)) * $(288)) + (r80_z % $(288))), dtype=tl.float32)
    r80_value = r80_value.to(tl.bfloat16)
    r80_value = tl.broadcast_to(r80_value, [$(rows)])
    tl.store($(vto_copy_23_ptr) + r80_z, r80_value)
  }

theorem source :
    (code 663552).surfaceBody = ((Kernels.original.surfaceBody).drop 410).take 5 := by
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
    (read0 : 663552≤b "vsoftmax") (fit : rows≤663552) (out : rows≤b "vto_copy_23") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_23" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vto_copy_23" _ _ r i outside


theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 55296 < rows)
    (input : s.mem "vsoftmax" 55296 = fp nan32) :
    (evaluate M rows s).val.mem "vto_copy_23" 55296 = bf nan16 := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_23" _ _ 55296 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input, read_fp]
  exact congrArg bf (by decide +kernel)

#axiomsClean source
#axiomsClean safe
#axiomsClean readback

end Convert

namespace WeightedValues

def code (rows cols : Nat) : ComputeKernel :=
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  triton {
    r81_row = tl.arange($(rows))
    r81_col = tl.arange($(cols))
    r81_lane = tl.arange($(288))
    for r81_group in range($(8)) {
r81_left = tl.load($(vto_copy_23_ptr) + (((((((r81_group % $(8)) * $(82944)) + (r81_row[:, None] * $(288)) + r81_lane[None, :]) / $(82944)) % $(8)) * $(82944)) + ((((((r81_group % $(8)) * $(82944)) + (r81_row[:, None] * $(288)) + r81_lane[None, :]) / $(288)) % $(288)) * $(288)) + ((((r81_group % $(8)) * $(82944)) + (r81_row[:, None] * $(288)) + r81_lane[None, :]) % $(288))), dtype=tl.bfloat16)
r81_right = tl.load($(vmm_3_ptr) + (((((((r81_group % $(8)) * $(36864)) + (r81_lane[:, None] * $(128)) + r81_col[None, :]) / $(128)) % $(288)) * $(2048)) + ((((((r81_group % $(8)) * $(36864)) + (r81_lane[:, None] * $(128)) + r81_col[None, :]) / $(36864)) % $(8)) * $(256)) + ((((r81_group % $(8)) * $(36864)) + (r81_lane[:, None] * $(128)) + r81_col[None, :]) % $(128)) + $(128)), dtype=tl.bfloat16)
r81_value = tl.dot(r81_left, r81_right)
r81_value = r81_value.to(tl.bfloat16)
tl.store($(vbmm_1_ptr) + ((r81_group * $(36864)) + (r81_row[:, None] * $(128)) + r81_col[None, :]), r81_value)
}
  }

theorem source :
    (code 288 128).surfaceBody = ((Kernels.original.surfaceBody).drop 415).take 4 := by
  rfl

def startOriginal60 (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyOriginal60 (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal60 (rows cols : Nat) :
    (code rows cols).surfaceBody = startOriginal60 rows cols ++
      [.forRangeDyn "r81_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal60 rows cols)] := rfl

structure AxesOriginal60 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r81_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r81_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [288] "r81_lane"=some (fun i=>i.1.val)

def prepareOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal60 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal60,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal60 rows cols (prepareOriginal60 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal60,State.setReg]

theorem safePrepareOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal60 rows cols) s := by
  simp [startOriginal60,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal60 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal60 rows cols) (s.setReg "r81_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal60,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal60 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤288) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 663552≤b "vto_copy_23") (source1 : 589824≤b "vmm_3") (out : 294912≤b "vbmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal60 rows cols) (s.setReg "r81_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal60,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem stableAxesOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal60 rows cols s) :
    AxesOriginal60 rows cols (workOriginal60 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal60,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def outputAddressOriginal60 {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*36864+ i.1.val*128+i.2.1.val

theorem outputInjectiveOriginal60 (rows cols : Nat) (g : Nat) (fit : cols≤128) :
    Function.Injective (@outputAddressOriginal60 rows cols g) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressOriginal60 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputFrameOriginal60 {rows cols : Nat} (rest : Algebra Word)  (s : State Word) (g : Nat)
    (axes : AxesOriginal60 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressOriginal60 g i) :
    (workOriginal60 rest  rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workOriginal60]
  exact State.scatter_frame "vbmm_1" (outputAddressOriginal60 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _
theorem first_word (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal60 rows cols s)
    (row : 192 < rows) (col : 0 < cols) (colsFit : cols ≤ 128)
    (probability : s.mem "vto_copy_23" 55296 = bf nan16)
    (weights : MemoryAs s "vmm_3" 589824 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    (workOriginal60 M rows cols s 0 axes).val.mem "vbmm_1" 24576 = bf nan16 := by
  let i : TileIndex [rows,cols] := (⟨192,row⟩,⟨0,col⟩,PUnit.unit)
  have selected : outputAddressOriginal60 0 i = 24576 := by norm_num [outputAddressOriginal60, i]
  rw [← selected]
  simp only [workOriginal60]
  erw [State.scatter_readback "vbmm_1" (outputAddressOriginal60 0) _ _ i
    (outputInjectiveOriginal60 rows cols 0 colsFit)]
  apply FirstNaNDot.word M
  · norm_num [i]
    rw [probability, read_bf]
  · norm_num [i]
    rw [weights 128 (by decide), read_bf]
    rfl

private structure Progress (s : State Word) (g : Nat) (p : State Word) : Prop where
  axes : AxesOriginal60 288 128 p
  first : 0 < g → p.mem "vbmm_1" 24576 = bf nan16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm_1" → p.mem r i = s.mem r i

attribute [local irreducible] prepareOriginal60 workOriginal60 in
theorem execute (M : Algebra Word) (s : State Word)
    (probability : s.mem "vto_copy_23" 55296 = bf nan16)
    (keys : MemoryAs s "vmm_3" 589824 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 415 |>.take 4) s t ∧ t.mem "vbmm_1" 24576 = bf nan16 := by
  let a := prepareOriginal60 M 288 128 s
  have setup : Trace (model M) limits (startOriginal60 288 128) s a.val :=
    ⟨a.property, safePrepareOriginal60 M 288 128 s limits⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal60
    rfl
  have initial : Progress s 0 a.val :=
    ⟨preparedOriginal60 M 288 128 s, fun h => False.elim (Nat.not_lt_zero _ h),
      fun r i _ => congrFun (congrFun same r) i⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (model M) limits (bodyOriginal60 288 128)
        (p.setReg "r81_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := workOriginal60 M 288 128 p g known.axes
    have ran : Trace (model M) limits (bodyOriginal60 288 128)
        (p.setReg "r81_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkOriginal60 M 288 128 p g known.axes limits (by decide) (by decide) live
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    refine ⟨t.val, ran, stableAxesOriginal60 M 288 128 p g known.axes, ?_, ?_⟩
    · intro _
      by_cases first : g = 0
      · subst g
        have pWeight := (known.frame "vto_copy_23" 55296 (by decide)).trans probability
        have keyRead : MemoryAs p "vmm_3" 589824 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) :=
          fun i hi => (known.frame "vmm_3" i (by decide)).trans (keys i hi)
        exact first_word M 288 128 p known.axes (by decide) (by decide) (by decide) pWeight keyRead
      · have away (i : TileIndex [288,128]) : 24576 ≠ outputAddressOriginal60 g i := by
          unfold outputAddressOriginal60
          omega
        exact (outputFrameOriginal60 M p g known.axes "vbmm_1" 24576 (Or.inr away)).trans (known.first (by omega))
    · intro r i outside
      exact (outputFrameOriginal60 M p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)
  obtain ⟨t, remainder, seen⟩ := indexed_loop (model M) limits "r81_group" 8
    (bodyOriginal60 288 128) (Progress s) a.val initial advance
  rw [← source, splitOriginal60]
  exact ⟨t, setup.concat remainder, seen.first (by decide)⟩


#axiomsClean source
#axiomsClean first_word
#axiomsClean execute

end WeightedValues

namespace Projection

def code (n1 : Nat) (rows cols : Nat) : ComputeKernel :=
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vmm_4_ptr : RegionName := "vmm_4"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r82_row = tl.arange($(rows))
    r82_col = tl.arange($(cols))
    r82_lane = tl.arange($(1024))
    r82_left = tl.load($(vbmm_1_ptr) + ((((((((((r82_row[:, None] * $(1024)) + r82_lane[None, :]) / $(1024)) % $(288)) * $(1024)) + (((r82_row[:, None] * $(1024)) + r82_lane[None, :]) % $(1024))) / $(128)) % $(8)) * $(n1)) + (((((r82_row[:, None] * $(1024)) + r82_lane[None, :]) / $(1024)) % $(288)) * $(128)) + (((((((r82_row[:, None] * $(1024)) + r82_lane[None, :]) / $(1024)) % $(288)) * $(1024)) + (((r82_row[:, None] * $(1024)) + r82_lane[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r82_right = tl.load($(vto_copy_6_ptr) + (((r82_col[None, :] % $(512)) * $(1024)) + (r82_lane[:, None] % $(1024))), dtype=tl.bfloat16)
    r82_value = tl.dot(r82_left, r82_right)
    r82_value = r82_value.to(tl.bfloat16)
    tl.store($(vmm_4_ptr) + ((r82_row[:, None] * $(512)) + r82_col[None, :]), r82_value)
  }

theorem source :
    (code 36864 288 512).surfaceBody = ((Kernels.original.surfaceBody).drop 419).take 8 := by
  rfl

def startOriginal61 (n1 : Nat) (rows cols : Nat) := (code n1 rows cols).surfaceBody.take 3

def bodyOriginal61 (n1 : Nat) (rows cols : Nat) := (code n1 rows cols).surfaceBody.drop 3

theorem splitOriginal61 (n1 : Nat) (rows cols : Nat) :
    (code n1 rows cols).surfaceBody = startOriginal61 n1 rows cols ++ bodyOriginal61 n1 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal61 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r82_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r82_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r82_lane"=some (fun i=>i.1.val)

def prepareOriginal61 (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal61 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal61,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedOriginal61 (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    AxesOriginal61 rows cols (prepareOriginal61 rest n1 rows cols s).val := by
  constructor <;> simp [prepareOriginal61,State.setReg]

theorem safePrepareOriginal61 (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal61 n1 rows cols) s := by
  simp [startOriginal61,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal61 (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (axes : AxesOriginal61 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal61 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal61,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal61 (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (axes : AxesOriginal61 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤288) (colsFit : cols≤512)
    (source0 : 294912≤b "vbmm_1") (source1 : 524288≤b "vto_copy_6") (out : 147456≤b "vmm_4") (fixed_n1 : n1=36864) :
    Safety.traceSafeList (model rest) b (bodyOriginal61 n1 rows cols) s := by
  simp [bodyOriginal61,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n1]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

def outputAddressOriginal61 {rows cols : Nat}  (i : TileIndex [rows,cols]) : Nat :=
   i.1.val*512+i.2.1.val

theorem outputInjectiveOriginal61 (rows cols : Nat)  (fit : cols≤512) :
    Function.Injective (@outputAddressOriginal61 rows cols ) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressOriginal61 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem first_word (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal61 rows cols s) (row : 192 < rows) (col : 0 < cols) (colsFit : cols ≤ 512)
    (value : s.mem "vbmm_1" 24576 = bf nan16)
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    (workOriginal61 M 36864 rows cols s axes).val.mem "vmm_4" 98304 = bf nan16 := by
  let i : TileIndex [rows,cols] := (⟨192,row⟩,⟨0,col⟩,PUnit.unit)
  change (workOriginal61 M 36864 rows cols s axes).val.mem "vmm_4" (outputAddressOriginal61 i) = _
  simp only [workOriginal61]
  erw [State.scatter_readback "vmm_4" outputAddressOriginal61 _ _ i
    (outputInjectiveOriginal61 rows cols colsFit)]
  apply FirstNaNDot.word M
  · norm_num [i]
    rw [value, read_bf]
  · norm_num [i]
    rw [weights 0 (by decide), read_bf]

attribute [local irreducible] prepareOriginal61 workOriginal61 in
theorem execute (M : Algebra Word) (s : State Word)
    (input : s.mem "vbmm_1" 24576 = bf nan16)
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 419 |>.take 8) s t ∧ t.mem "vmm_4" 98304 = bf nan16 := by
  let a := prepareOriginal61 M 36864 288 512 s
  let axes := preparedOriginal61 M 36864 288 512 s
  let t := workOriginal61 M 36864 288 512 a.val axes
  have started : Trace (model M) limits (startOriginal61 36864 288 512) s a.val :=
    ⟨a.property, safePrepareOriginal61 M 36864 288 512 s limits⟩
  have done : Trace (model M) limits (bodyOriginal61 36864 288 512) a.val t.val :=
    ⟨t.property, safeWorkOriginal61 M 36864 288 512 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal61
    rfl
  have words : MemoryAs a.val "vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i hi
    rw [same]
    exact weights i hi
  have first : a.val.mem "vbmm_1" 24576 = bf nan16 := by
    rw [same, input]
  rw [← source, splitOriginal61]
  exact ⟨t.val, started.concat done,
    first_word M 288 512 a.val axes (by decide) (by decide) (by decide) first words⟩


#axiomsClean source
#axiomsClean first_word
#axiomsClean execute

end Projection

theorem execute (M : Algebra Word) (s : State Word)
    (probability : s.mem "vsoftmax" 55296 = fp nan32)
    (keys : MemoryAs s "vmm_3" 589824 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 410 |>.take 17) s t ∧
      t.mem "vmm_4" 98304 = bf nan16 := by
  let a := (Convert.evaluate M 663552 s).val
  have narrowed := pin
    (show Trace (model M) limits (Convert.code 663552).surfaceBody s a from
      ⟨(Convert.evaluate M 663552 s).property,
        Convert.safe M 663552 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (Convert.source)
  have nanWeight := Convert.readback M 663552 s (by decide) probability
  obtain ⟨b, ranB, value⟩ := WeightedValues.execute M a nanWeight
    (keep narrowed (by decide +kernel) keys)
  obtain ⟨c, ranC, output⟩ := Projection.execute M b value
    (keep (narrowed.concat ranB) (by decide +kernel) weights)
  exact ⟨c, pin (narrowed.concat (ranB.concat ranC)) (by rfl), output⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceValue

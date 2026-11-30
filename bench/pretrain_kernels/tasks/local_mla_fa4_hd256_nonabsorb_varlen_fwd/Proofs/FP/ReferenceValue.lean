import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original62OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceValue

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := ProjectionPrefix.bounds

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (run : Trace M limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code readonly s t run.ran).trans (data i inside)

namespace Convert

def code (rows : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  triton {
    r79_z = tl.arange($(rows))
    r79_value = tl.load($(vsoftmax_ptr) + ((((r79_z / $(16384)) % $(8)) * $(16384)) + (((r79_z / $(128)) % $(128)) * $(128)) + (r79_z % $(128))), dtype=tl.float32)
    r79_value = r79_value.to(tl.bfloat16)
    r79_value = tl.broadcast_to(r79_value, [$(rows)])
    tl.store($(vto_copy_23_ptr) + r79_z, r79_value)
  }

theorem source :
    (code 131072).surfaceBody = ((Kernels.original.surfaceBody).drop 406).take 5 := by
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
    (read0 : 131072≤b "vsoftmax") (fit : rows≤131072) (out : rows≤b "vto_copy_23") :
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


theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vsoftmax" 0 = fp nan32) :
    (evaluate M rows s).val.mem "vto_copy_23" 0 = bf nan16 := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_23" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input, read_fp]
  exact congrArg bf (by decide +kernel)

#axiomsClean source
#axiomsClean safe
#axiomsClean readback

end Convert

namespace Store

def code (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vmm_4_ptr : RegionName := "vmm_4"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vmm_4_ptr) + ((((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody).drop 423).take 4 := by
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
    (read0 : 65536≤b "vmm_4") (fit : rows≤65536) (out : rows≤b "out") :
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
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "out" _ _ r i outside


theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vmm_4" 0 = bf nan16) :
    (evaluate M rows s).val.mem "out" 0 = bf nan16 := by
  simp only [evaluate]
  rw [dense_at rows "out" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input, read_bf]
  rfl

#axiomsClean source
#axiomsClean safe
#axiomsClean readback

end Store


namespace WeightedValues

def code (rows cols : Nat) : ComputeKernel :=
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  triton {
    r80_row = tl.arange($(rows))
    r80_col = tl.arange($(cols))
    r80_lane = tl.arange($(128))
    for r80_group in range($(8)) {
      r80_left = tl.load($(vto_copy_23_ptr) + (((((((r80_group % $(8)) * $(16384)) + (r80_row[:, None] * $(128)) + r80_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r80_group % $(8)) * $(16384)) + (r80_row[:, None] * $(128)) + r80_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r80_group % $(8)) * $(16384)) + (r80_row[:, None] * $(128)) + r80_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r80_right = tl.load($(vmm_3_ptr) + (((((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) / $(256)) % $(128)) * $(3584)) + ((((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) / $(32768)) % $(8)) * $(448)) + ((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) % $(256)) + $(192)), dtype=tl.bfloat16)
      r80_value = tl.dot(r80_left, r80_right)
      r80_value = r80_value.to(tl.bfloat16)
      tl.store($(vbmm_1_ptr) + ((r80_group * $(32768)) + (r80_row[:, None] * $(256)) + r80_col[None, :]), r80_value)
    }
  }

theorem source :
    (code 128 256).surfaceBody = ((Kernels.original.surfaceBody).drop 411).take 4 := by
  rfl

def startOriginal60 (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyOriginal60 (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal60 (rows cols : Nat) :
    (code rows cols).surfaceBody = startOriginal60 rows cols ++
      [.forRangeDyn "r80_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal60 rows cols)] := rfl

structure AxesOriginal60 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r80_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r80_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r80_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (bodyOriginal60 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group))=some t} := by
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
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤256) (groupFit : group<8)
    (source0 : 131072≤b "vto_copy_23") (source1 : 458752≤b "vmm_3") (out : 262144≤b "vbmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal60 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group)) := by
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
  g*32768+ i.1.val*256+i.2.1.val

theorem outputInjectiveOriginal60 (rows cols : Nat) (g : Nat) (fit : cols≤256) :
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
    (row : 0 < rows) (col : 0 < cols) (colsFit : cols ≤ 256)
    (probability : s.mem "vto_copy_23" 0 = bf nan16)
    (weights : MemoryAs s "vmm_3" 458752 (fun i => bf (headLane Bool.false (decide (i % 448 = 0))))) :
    (workOriginal60 M rows cols s 0 axes).val.mem "vbmm_1" 0 = bf nan16 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  change (workOriginal60 M rows cols s 0 axes).val.mem "vbmm_1" (outputAddressOriginal60 0 i) = _
  simp only [workOriginal60]
  erw [State.scatter_readback "vbmm_1" (outputAddressOriginal60 0) _ _ i
    (outputInjectiveOriginal60 rows cols 0 colsFit)]
  apply FirstNaNDot.word M
  · norm_num [i]
    rw [probability, read_bf]
  · norm_num [i]
    rw [weights 192 (by decide), read_bf]
    rfl

private structure Progress (s : State Word) (g : Nat) (p : State Word) : Prop where
  axes : AxesOriginal60 128 256 p
  first : 0 < g → p.mem "vbmm_1" 0 = bf nan16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm_1" → p.mem r i = s.mem r i

attribute [local irreducible] prepareOriginal60 workOriginal60 in
theorem execute (M : Algebra Word) (s : State Word)
    (probability : s.mem "vto_copy_23" 0 = bf nan16)
    (keys : MemoryAs s "vmm_3" 458752 (fun i => bf (headLane Bool.false (decide (i % 448 = 0))))) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 411 |>.take 4) s t ∧ t.mem "vbmm_1" 0 = bf nan16 := by
  let a := prepareOriginal60 M 128 256 s
  have setup : Trace (model M) limits (startOriginal60 128 256) s a.val :=
    ⟨a.property, safePrepareOriginal60 M 128 256 s limits⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal60
    rfl
  have initial : Progress s 0 a.val :=
    ⟨preparedOriginal60 M 128 256 s, fun h => False.elim (Nat.not_lt_zero _ h),
      fun r i _ => congrFun (congrFun same r) i⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (model M) limits (bodyOriginal60 128 256)
        (p.setReg "r80_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := workOriginal60 M 128 256 p g known.axes
    have ran : Trace (model M) limits (bodyOriginal60 128 256)
        (p.setReg "r80_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkOriginal60 M 128 256 p g known.axes limits (by decide) (by decide) live
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    refine ⟨t.val, ran, stableAxesOriginal60 M 128 256 p g known.axes, ?_, ?_⟩
    · intro _
      by_cases first : g = 0
      · subst g
        have pWeight := (known.frame "vto_copy_23" 0 (by decide)).trans probability
        have keyRead : MemoryAs p "vmm_3" 458752 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))) :=
          fun i hi => (known.frame "vmm_3" i (by decide)).trans (keys i hi)
        exact first_word M 128 256 p known.axes (by decide) (by decide) (by decide) pWeight keyRead
      · have away (i : TileIndex [128,256]) : 0 ≠ outputAddressOriginal60 g i := by
          unfold outputAddressOriginal60
          omega
        exact (outputFrameOriginal60 M p g known.axes "vbmm_1" 0 (Or.inr away)).trans (known.first (by omega))
    · intro r i outside
      exact (outputFrameOriginal60 M p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)
  obtain ⟨t, remainder, seen⟩ := indexed_loop (model M) limits "r80_group" 8
    (bodyOriginal60 128 256) (Progress s) a.val initial advance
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
    r81_row = tl.arange($(rows))
    r81_col = tl.arange($(cols))
    r81_lane = tl.arange($(2048))
    r81_left = tl.load($(vbmm_1_ptr) + ((((((((((r81_row[:, None] * $(2048)) + r81_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r81_row[:, None] * $(2048)) + r81_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(n1)) + (((((r81_row[:, None] * $(2048)) + r81_lane[None, :]) / $(2048)) % $(128)) * $(256)) + (((((((r81_row[:, None] * $(2048)) + r81_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r81_row[:, None] * $(2048)) + r81_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r81_right = tl.load($(vto_copy_6_ptr) + (((r81_col[None, :] % $(512)) * $(2048)) + (r81_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r81_value = tl.dot(r81_left, r81_right)
    r81_value = r81_value.to(tl.bfloat16)
    tl.store($(vmm_4_ptr) + ((r81_row[:, None] * $(512)) + r81_col[None, :]), r81_value)
  }

theorem source :
    (code 32768 128 512).surfaceBody = ((Kernels.original.surfaceBody).drop 415).take 8 := by
  rfl

def startOriginal61 (n1 : Nat) (rows cols : Nat) := (code n1 rows cols).surfaceBody.take 3

def bodyOriginal61 (n1 : Nat) (rows cols : Nat) := (code n1 rows cols).surfaceBody.drop 3

theorem splitOriginal61 (n1 : Nat) (rows cols : Nat) :
    (code n1 rows cols).surfaceBody = startOriginal61 n1 rows cols ++ bodyOriginal61 n1 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal61 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r81_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r81_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [2048] "r81_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 262144≤b "vbmm_1") (source1 : 1048576≤b "vto_copy_6") (out : 65536≤b "vmm_4") (fixed_n1 : n1=32768) :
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
    (axes : AxesOriginal61 rows cols s) (row : 0 < rows) (col : 0 < cols) (colsFit : cols ≤ 512)
    (value : s.mem "vbmm_1" 0 = bf nan16)
    (weights : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)) :
    (workOriginal61 M 32768 rows cols s axes).val.mem "vmm_4" 0 = bf nan16 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  change (workOriginal61 M 32768 rows cols s axes).val.mem "vmm_4" (outputAddressOriginal61 i) = _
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
    (input : s.mem "vbmm_1" 0 = bf nan16)
    (weights : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 415 |>.take 8) s t ∧ t.mem "vmm_4" 0 = bf nan16 := by
  let a := prepareOriginal61 M 32768 128 512 s
  let axes := preparedOriginal61 M 32768 128 512 s
  let t := workOriginal61 M 32768 128 512 a.val axes
  have started : Trace (model M) limits (startOriginal61 32768 128 512) s a.val :=
    ⟨a.property, safePrepareOriginal61 M 32768 128 512 s limits⟩
  have done : Trace (model M) limits (bodyOriginal61 32768 128 512) a.val t.val :=
    ⟨t.property, safeWorkOriginal61 M 32768 128 512 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal61
    rfl
  have words : MemoryAs a.val "vto_copy_6" 1048576 (fun _ => bf plus16) := by
    intro i hi
    rw [same]
    exact weights i hi
  have first : a.val.mem "vbmm_1" 0 = bf nan16 := by
    rw [same, input]
  rw [← source, splitOriginal61]
  exact ⟨t.val, started.concat done,
    first_word M 128 512 a.val axes (by decide) (by decide) (by decide) first words⟩


#axiomsClean source
#axiomsClean first_word
#axiomsClean execute

end Projection

private theorem partition :
    ((Kernels.original.surfaceBody).drop 406).take 5 ++
      (((Kernels.original.surfaceBody).drop 411).take 4 ++
        (((Kernels.original.surfaceBody).drop 415).take 8 ++
          ((Kernels.original.surfaceBody).drop 423).take 4)) =
      ((Kernels.original.surfaceBody).drop 406).take 21 := by
  rfl

attribute [local irreducible] Convert.evaluate Store.evaluate in
theorem execute (M : Algebra Word) (s : State Word)
    (probability : s.mem "vsoftmax" 0 = fp nan32)
    (keys : MemoryAs s "vmm_3" 458752 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))))
    (weights : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 406 |>.take 21) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let a := (Convert.evaluate M 131072 s).val
  have narrowed := pin
    (show Trace (model M) limits (Convert.code 131072).surfaceBody s a from
      ⟨(Convert.evaluate M 131072 s).property,
        Convert.safe M 131072 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (Convert.source)
  have nanWeight := Convert.readback M 131072 s (by decide) probability
  obtain ⟨b, ranB, value⟩ := WeightedValues.execute M a nanWeight
    (keep narrowed (by decide +kernel) keys)
  obtain ⟨c, ranC, output⟩ := Projection.execute M b value
    (keep (narrowed.concat ranB) (by decide +kernel) weights)
  let t := (Store.evaluate M 65536 c).val
  have ranT := pin
    (show Trace (model M) limits (Store.code 65536).surfaceBody c t from
      ⟨(Store.evaluate M 65536 c).property,
        Store.safe M 65536 c limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (Store.source)
  exact ⟨t, pin (narrowed.concat (ranB.concat (ranC.concat ranT))) partition,
    Store.readback M 65536 c (by decide) output⟩

#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceValue

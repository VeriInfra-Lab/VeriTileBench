import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment2Matrices

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := BufferBounds.bounds

namespace Rotary

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  triton {
    r78_row = tl.arange($(rows))
    r78_col = tl.arange($(cols))
    r78_lane = tl.arange($(64))
    for r78_group in range($(8)) {
      r78_left = tl.load($(candidate_vto_copy_33_ptr) + (((((((r78_group % $(8)) * $(1024)) + (r78_row[:, None] * $(64)) + r78_lane[None, :]) / $(1024)) % $(8)) * $(1024)) + ((((((r78_group % $(8)) * $(1024)) + (r78_row[:, None] * $(64)) + r78_lane[None, :]) / $(64)) % $(16)) * $(64)) + ((((r78_group % $(8)) * $(1024)) + (r78_row[:, None] * $(64)) + r78_lane[None, :]) % $(64))), dtype=tl.float32)
      r78_right = tl.load($(candidate_vto_copy_34_ptr) + ((((((r78_group % $(8)) * $(1024)) + (r78_lane[:, None] * $(16)) + r78_col[None, :]) % $(16)) * $(64)) + (((((r78_group % $(8)) * $(1024)) + (r78_lane[:, None] * $(16)) + r78_col[None, :]) / $(16)) % $(64))), dtype=tl.float32)
      r78_value = tl.dot(r78_left, r78_right)
      r78_value = r78_value.to(tl.float32)
      tl.store($(candidate_vbmm_4_ptr) + ((r78_group * $(256)) + (r78_row[:, None] * $(16)) + r78_col[None, :]), r78_value)
    }
  }

theorem source (shifted : Bool) :
    (code 16 16).surfaceBody = ((SourceLayout.candidateBody shifted).drop 408).take 4 := by
  cases shifted <;> rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r78_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r78_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r78_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r78_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r78_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤16) (colsFit : cols≤16) (groupFit : group<8)
    (source0 : 8192≤b "candidate_vto_copy_33") (source1 : 1024≤b "candidate_vto_copy_34") (out : 2048≤b "candidate_vbmm_4") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r78_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem keep_axes (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (group_run rest rows cols s group axes).val := by
  constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 408 |>.take 4) s t := by
  let a := prepare M 16 16 s
  have start : Trace (model M) limits (axesCode 16 16) s a.val :=
    ⟨a.property, prepare_safe M 16 16 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 16 16 p) :
      ∃ t, Trace (model M) limits (groupCode 16 16)
        (p.setReg "r78_group" .nat [] (fun _ => g)) t ∧ Axes 16 16 t := by
    let work := group_run M 16 16 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 16 16 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 16 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r78_group" 8 (groupCode 16 16)
    (fun _ => Axes 16 16) a.val (axes_ready M 16 16 s) each
  have ran : Trace (model M) limits (code 16 16).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, TraceSources.pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Rotary

namespace Latent

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  let candidate_vto_copy_36_ptr : RegionName := "candidate_vto_copy_36"
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  triton {
    r81_row = tl.arange($(rows))
    r81_col = tl.arange($(cols))
    r81_lane = tl.arange($(512))
    r81_left = tl.load($(candidate_vto_copy_35_ptr) + ((((((r81_row[:, None] * $(512)) + r81_lane[None, :]) / $(8192)) % $(8)) * $(8192)) + (((((r81_row[:, None] * $(512)) + r81_lane[None, :]) / $(512)) % $(16)) * $(512)) + (((r81_row[:, None] * $(512)) + r81_lane[None, :]) % $(512))), dtype=tl.float32)
    r81_right = tl.load($(candidate_vto_copy_36_ptr) + (((((r81_lane[:, None] * $(16)) + r81_col[None, :]) % $(16)) * $(512)) + ((((r81_lane[:, None] * $(16)) + r81_col[None, :]) / $(16)) % $(512))), dtype=tl.float32)
    r81_value = tl.dot(r81_left, r81_right)
    r81_value = r81_value.to(tl.float32)
    tl.store($(candidate_vmm_5_ptr) + ((r81_row[:, None] * $(16)) + r81_col[None, :]), r81_value)
  }

theorem source (shifted : Bool) :
    (code 128 16).surfaceBody = ((SourceLayout.candidateBody shifted).drop 422).take 8 := by
  cases shifted <;> rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r81_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r81_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r81_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem safePrepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start rows cols) s := by
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤16)
    (source0 : 65536≤b "candidate_vto_copy_35") (source1 : 8192≤b "candidate_vto_copy_36") (out : 2048≤b "candidate_vmm_5") :
    Safety.traceSafeList (model rest) b (body rows cols) s := by
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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



attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 422 |>.take 8) s t := by
  let a := prepare M 128 16 s
  let axes := prepared M 128 16 s
  let t := work M 128 16 a.val axes
  have setup : Trace (model M) limits (start 128 16) s a.val :=
    ⟨a.property, safePrepare M 128 16 s limits⟩
  have done : Trace (model M) limits (body 128 16) a.val t.val :=
    ⟨t.property, safeWork M 128 16 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (model M) limits (code 128 16).surfaceBody s t.val := by
    rw [split]
    exact setup.concat done
  exact ⟨t.val, TraceSources.pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Latent

namespace Value

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_37_ptr : RegionName := "candidate_vto_copy_37"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  triton {
    r90_row = tl.arange($(rows))
    r90_col = tl.arange($(cols))
    r90_lane = tl.arange($(16))
    r90_left = tl.load($(candidate_vto_copy_37_ptr) + ((((((r90_row[:, None] * $(16)) + r90_lane[None, :]) / $(256)) % $(8)) * $(256)) + (((((r90_row[:, None] * $(16)) + r90_lane[None, :]) / $(16)) % $(16)) * $(16)) + (((r90_row[:, None] * $(16)) + r90_lane[None, :]) % $(16))), dtype=tl.bfloat16)
    r90_right = tl.load($(candidate_vto_copy_23_ptr) + ((((((r90_lane[:, None] * $(512)) + r90_col[None, :]) / $(512)) % $(16)) * $(512)) + (((r90_lane[:, None] * $(512)) + r90_col[None, :]) % $(512)) + $(24576)), dtype=tl.bfloat16)
    r90_value = tl.dot(r90_left, r90_right)
    r90_value = r90_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_6_ptr) + ((r90_row[:, None] * $(512)) + r90_col[None, :]), r90_value)
  }

theorem source (shifted : Bool) :
    (code 128 512).surfaceBody = ((SourceLayout.candidateBody shifted).drop 473).take 8 := by
  cases shifted <;> rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r90_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r90_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [16] "r90_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem safePrepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start rows cols) s := by
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 2048≤b "candidate_vto_copy_37") (source1 : 65536≤b "candidate_vto_copy_23") (out : 65536≤b "candidate_vmm_6") :
    Safety.traceSafeList (model rest) b (body rows cols) s := by
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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



attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 473 |>.take 8) s t := by
  let a := prepare M 128 512 s
  let axes := prepared M 128 512 s
  let t := work M 128 512 a.val axes
  have setup : Trace (model M) limits (start 128 512) s a.val :=
    ⟨a.property, safePrepare M 128 512 s limits⟩
  have done : Trace (model M) limits (body 128 512) a.val t.val :=
    ⟨t.property, safeWork M 128 512 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (model M) limits (code 128 512).surfaceBody s t.val := by
    rw [split]
    exact setup.concat done
  exact ⟨t.val, TraceSources.pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment2Matrices

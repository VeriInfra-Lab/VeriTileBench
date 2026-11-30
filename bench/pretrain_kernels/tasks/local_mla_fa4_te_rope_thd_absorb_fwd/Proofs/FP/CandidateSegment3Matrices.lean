import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment3Matrices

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
  let candidate_vto_copy_38_ptr : RegionName := "candidate_vto_copy_38"
  let candidate_vto_copy_39_ptr : RegionName := "candidate_vto_copy_39"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  triton {
    r93_row = tl.arange($(rows))
    r93_col = tl.arange($(cols))
    r93_lane = tl.arange($(64))
    for r93_group in range($(8)) {
      r93_left = tl.load($(candidate_vto_copy_38_ptr) + (((((((r93_group % $(8)) * $(4096)) + (r93_row[:, None] * $(64)) + r93_lane[None, :]) / $(4096)) % $(8)) * $(4096)) + ((((((r93_group % $(8)) * $(4096)) + (r93_row[:, None] * $(64)) + r93_lane[None, :]) / $(64)) % $(64)) * $(64)) + ((((r93_group % $(8)) * $(4096)) + (r93_row[:, None] * $(64)) + r93_lane[None, :]) % $(64))), dtype=tl.float32)
      r93_right = tl.load($(candidate_vto_copy_39_ptr) + ((((((r93_group % $(8)) * $(4096)) + (r93_lane[:, None] * $(64)) + r93_col[None, :]) % $(64)) * $(64)) + (((((r93_group % $(8)) * $(4096)) + (r93_lane[:, None] * $(64)) + r93_col[None, :]) / $(64)) % $(64))), dtype=tl.float32)
      r93_value = tl.dot(r93_left, r93_right)
      r93_value = r93_value.to(tl.float32)
      tl.store($(candidate_vbmm_5_ptr) + ((r93_group * $(4096)) + (r93_row[:, None] * $(64)) + r93_col[None, :]), r93_value)
    }
  }

theorem source (shifted : Bool) :
    (code 64 64).surfaceBody = ((SourceLayout.candidateBody shifted).drop 491).take 4 := by
  cases shifted <;> rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r93_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r93_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r93_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r93_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r93_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤64) (colsFit : cols≤64) (groupFit : group<8)
    (source0 : 32768≤b "candidate_vto_copy_38") (source1 : 4096≤b "candidate_vto_copy_39") (out : 32768≤b "candidate_vbmm_5") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r93_group" .nat [] (fun _=>group)) := by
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
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 491 |>.take 4) s t := by
  let a := prepare M 64 64 s
  have start : Trace (model M) limits (axesCode 64 64) s a.val :=
    ⟨a.property, prepare_safe M 64 64 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 64 64 p) :
      ∃ t, Trace (model M) limits (groupCode 64 64)
        (p.setReg "r93_group" .nat [] (fun _ => g)) t ∧ Axes 64 64 t := by
    let work := group_run M 64 64 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 64 64 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 64 64 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r93_group" 8 (groupCode 64 64)
    (fun _ => Axes 64 64) a.val (axes_ready M 64 64 s) each
  have ran : Trace (model M) limits (code 64 64).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, TraceSources.pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Rotary

namespace Latent

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_40_ptr : RegionName := "candidate_vto_copy_40"
  let candidate_vto_copy_41_ptr : RegionName := "candidate_vto_copy_41"
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  triton {
    r96_row = tl.arange($(rows))
    r96_col = tl.arange($(cols))
    r96_lane = tl.arange($(512))
    r96_left = tl.load($(candidate_vto_copy_40_ptr) + ((((((r96_row[:, None] * $(512)) + r96_lane[None, :]) / $(32768)) % $(8)) * $(32768)) + (((((r96_row[:, None] * $(512)) + r96_lane[None, :]) / $(512)) % $(64)) * $(512)) + (((r96_row[:, None] * $(512)) + r96_lane[None, :]) % $(512))), dtype=tl.float32)
    r96_right = tl.load($(candidate_vto_copy_41_ptr) + (((((r96_lane[:, None] * $(64)) + r96_col[None, :]) % $(64)) * $(512)) + ((((r96_lane[:, None] * $(64)) + r96_col[None, :]) / $(64)) % $(512))), dtype=tl.float32)
    r96_value = tl.dot(r96_left, r96_right)
    r96_value = r96_value.to(tl.float32)
    tl.store($(candidate_vmm_7_ptr) + ((r96_row[:, None] * $(64)) + r96_col[None, :]), r96_value)
  }

theorem source (shifted : Bool) :
    (code 512 64).surfaceBody = ((SourceLayout.candidateBody shifted).drop 505).take 8 := by
  cases shifted <;> rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r96_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r96_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r96_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤512) (colsFit : cols≤64)
    (source0 : 262144≤b "candidate_vto_copy_40") (source1 : 32768≤b "candidate_vto_copy_41") (out : 32768≤b "candidate_vmm_7") :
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
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 505 |>.take 8) s t := by
  let a := prepare M 512 64 s
  let axes := prepared M 512 64 s
  let t := work M 512 64 a.val axes
  have setup : Trace (model M) limits (start 512 64) s a.val :=
    ⟨a.property, safePrepare M 512 64 s limits⟩
  have done : Trace (model M) limits (body 512 64) a.val t.val :=
    ⟨t.property, safeWork M 512 64 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (model M) limits (code 512 64).surfaceBody s t.val := by
    rw [split]
    exact setup.concat done
  exact ⟨t.val, TraceSources.pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Latent

namespace Value

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_42_ptr : RegionName := "candidate_vto_copy_42"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  triton {
    r105_row = tl.arange($(rows))
    r105_col = tl.arange($(cols))
    r105_lane = tl.arange($(64))
    r105_left = tl.load($(candidate_vto_copy_42_ptr) + ((((((r105_row[:, None] * $(64)) + r105_lane[None, :]) / $(4096)) % $(8)) * $(4096)) + (((((r105_row[:, None] * $(64)) + r105_lane[None, :]) / $(64)) % $(64)) * $(64)) + (((r105_row[:, None] * $(64)) + r105_lane[None, :]) % $(64))), dtype=tl.bfloat16)
    r105_right = tl.load($(candidate_vto_copy_23_ptr) + ((((((r105_lane[:, None] * $(512)) + r105_col[None, :]) / $(512)) % $(64)) * $(512)) + (((r105_lane[:, None] * $(512)) + r105_col[None, :]) % $(512)) + $(32768)), dtype=tl.bfloat16)
    r105_value = tl.dot(r105_left, r105_right)
    r105_value = r105_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_8_ptr) + ((r105_row[:, None] * $(512)) + r105_col[None, :]), r105_value)
  }

theorem source (shifted : Bool) :
    (code 512 512).surfaceBody = ((SourceLayout.candidateBody shifted).drop 556).take 8 := by
  cases shifted <;> rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r105_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r105_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r105_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤512) (colsFit : cols≤512)
    (source0 : 32768≤b "candidate_vto_copy_42") (source1 : 65536≤b "candidate_vto_copy_23") (out : 262144≤b "candidate_vmm_8") :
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
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 556 |>.take 8) s t := by
  let a := prepare M 512 512 s
  let axes := prepared M 512 512 s
  let t := work M 512 512 a.val axes
  have setup : Trace (model M) limits (start 512 512) s a.val :=
    ⟨a.property, safePrepare M 512 512 s limits⟩
  have done : Trace (model M) limits (body 512 512) a.val t.val :=
    ⟨t.property, safeWork M 512 512 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (model M) limits (code 512 512).surfaceBody s t.val := by
    rw [split]
    exact setup.concat done
  exact ⟨t.val, TraceSources.pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment3Matrices

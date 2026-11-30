import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateHeadGradientTile

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


inductive Portion
  | key | value

def offset : Portion → Nat
  | .key => 543
  | .value => 539

def rowCount (_ : Portion) : Nat := 256

def laneCount : Portion → Nat
  | .key => 1536
  | .value => 2048

def sourceRegion : Portion → RegionName
  | .key => "candidate_vadd_9"
  | .value => "candidate_vadd_8"

def resultRegion : Portion → RegionName
  | .key => "candidate_vbmm_15"
  | .value => "candidate_vbmm_14"

private def rowName : Portion → RegName
  | .key => "r105_row"
  | .value => "r104_row"

private def colName : Portion → RegName
  | .key => "r105_col"
  | .value => "r104_col"

private def laneName : Portion → RegName
  | .key => "r105_lane"
  | .value => "r104_lane"

def groupName : Portion → RegName
  | .key => "r105_group"
  | .value => "r104_group"

def code (rows cols : Nat) (part : Portion) : ComputeKernel :=
  let lhs := sourceRegion part
  let rhs : RegionName := "candidate_vto_copy_5"
  let dst := resultRegion part
  match part with
  | .key => triton {
      r105_row = tl.arange($(rows))
      r105_col = tl.arange($(cols))
      r105_lane = tl.arange($(1536))
      for r105_group in range($(1)) {
        r105_left = tl.load($(lhs) + ((((((r105_row[:, None] * $(1536)) + r105_lane[None, :]) / $(1536)) % $(256)) * $(2048)) + (((((r105_row[:, None] * $(1536)) + r105_lane[None, :]) / $(192)) % $(8)) * $(256)) + (((r105_row[:, None] * $(1536)) + r105_lane[None, :]) % $(192))), dtype=tl.bfloat16)
        r105_right = tl.load($(rhs) + ((((((r105_col[None, :] * $(1536)) + r105_lane[:, None]) / $(192)) % $(8)) * $(114688)) + ((((r105_col[None, :] * $(1536)) + r105_lane[:, None]) % $(192)) * $(256)) + ((((r105_col[None, :] * $(1536)) + r105_lane[:, None]) / $(1536)) % $(256))), dtype=tl.bfloat16)
        r105_value = tl.dot(r105_left, r105_right)
        r105_value = r105_value.to(tl.bfloat16)
        tl.store($(dst) + ((r105_group * $(65536)) + (r105_row[:, None] * $(256)) + r105_col[None, :]), r105_value)
      }
    }
  | .value => triton {
      r104_row = tl.arange($(rows))
      r104_col = tl.arange($(cols))
      r104_lane = tl.arange($(2048))
      for r104_group in range($(1)) {
        r104_left = tl.load($(lhs) + ((((((r104_row[:, None] * $(2048)) + r104_lane[None, :]) / $(2048)) % $(256)) * $(2048)) + (((((r104_row[:, None] * $(2048)) + r104_lane[None, :]) / $(256)) % $(8)) * $(256)) + (((r104_row[:, None] * $(2048)) + r104_lane[None, :]) % $(256))), dtype=tl.bfloat16)
        r104_right = tl.load($(rhs) + ((((((r104_col[None, :] * $(2048)) + r104_lane[:, None]) / $(256)) % $(8)) * $(114688)) + ((((r104_col[None, :] * $(2048)) + r104_lane[:, None]) % $(256)) * $(256)) + ((((r104_col[None, :] * $(2048)) + r104_lane[:, None]) / $(2048)) % $(256)) + $(49152)), dtype=tl.bfloat16)
        r104_value = tl.dot(r104_left, r104_right)
        r104_value = r104_value.to(tl.bfloat16)
        tl.store($(dst) + ((r104_group * $(65536)) + (r104_row[:, None] * $(256)) + r104_col[None, :]), r104_value)
      }
    }

theorem source (part : Portion) :
    (code (rowCount part) 256 part).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset part)).take 4 := by
  cases part <;> rfl

def axesCode (rows cols : Nat) (part : Portion) := (code rows cols part).surfaceBody.take 3

def groupCode (rows cols : Nat) (part : Portion) : List ComputeStmt :=
  match ((code rows cols part).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) (part : Portion) :
    (code rows cols part).surfaceBody = axesCode rows cols part ++
      [.forRangeDyn (groupName part) (.constNat 0) (.constNat 1) (.constNat 1) (groupCode rows cols part)] := by
  cases part <;> rfl

structure Axes (rows cols : Nat) (part : Portion) (s : State Word) : Prop where
  row : s.regs .nat [rows] (rowName part) = some (fun i => i.1.val)
  col : s.regs .nat [cols] (colName part) = some (fun i => i.1.val)
  reduction : s.regs .nat [laneCount part] (laneName part) = some (fun i => i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode rows cols part) s=some t} := by
  cases part
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
    try rfl

theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word) :
    Axes rows cols part (prepare rest rows cols part s).val := by
  cases part <;> constructor <;> simp [prepare, rowName, colName, laneName, laneCount, State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (backend rest) b (axesCode rows cols part) s := by
  cases part <;> simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word) (group : Nat) (axes : Axes rows cols part s) :
    {t : State Word // run (backend rest) (groupCode rows cols part) (s.setReg (groupName part) .nat [] (fun _=>group))=some t} := by
  cases part
  all_goals
    have row := axes.row
    have col := axes.col
    have reduction := axes.reduction
    simp only [rowName, colName, laneName, laneCount] at row col reduction
    refine ⟨?_,?_⟩
    swap
    simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,row,col,reduction,groupName,sourceRegion,resultRegion]
    try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word) (group : Nat) (axes : Axes rows cols part s)
    (b : RegionName→Nat) (rowsFit : rows ≤ rowCount part) (colsFit : cols ≤ 256) (groupZero : group = 0)
    (source0 : 524288 ≤ b (sourceRegion part)) (source1 : 917504 ≤ b "candidate_vto_copy_5")
    (out : rowCount part * 256 ≤ b (resultRegion part)) :
    Safety.traceSafeList (backend rest) b (groupCode rows cols part) (s.setReg (groupName part) .nat [] (fun _=>group)) := by
  subst group
  cases part <;> simp only [rowCount, sourceRegion, resultRegion] at rowsFit source0 out
  all_goals
    have row := axes.row
    have col := axes.col
    have reduction := axes.reduction
    simp only [rowName, colName, laneName, laneCount] at row col reduction
    simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,row,col,reduction,groupName,sourceRegion,resultRegion]
  all_goals repeat' constructor
  all_goals
    try intro i
    try intro j
    try intro restIndex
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

#axiomsClean source
#axiomsClean group_safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateHeadGradientTile

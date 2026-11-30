import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateWeightTile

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
  | .key => 684
  | .value => 688

def rowCount : Portion → Nat
  | .key => 1536
  | .value => 2048

def sourceRegion : Portion → RegionName
  | .key => "candidate_vcat_12"
  | .value => "candidate_vcat_13"

def resultRegion : Portion → RegionName
  | .key => "candidate_vbmm_22"
  | .value => "candidate_vbmm_23"

private def rowName : Portion → RegName
  | .key => "r134_row"
  | .value => "r135_row"

private def colName : Portion → RegName
  | .key => "r134_col"
  | .value => "r135_col"

private def laneName : Portion → RegName
  | .key => "r134_lane"
  | .value => "r135_lane"

def groupName : Portion → RegName
  | .key => "r134_group"
  | .value => "r135_group"

def code (rows cols : Nat) (part : Portion) : ComputeKernel :=
  let lhs := sourceRegion part
  let rhs : RegionName := "candidate_vto_copy_22"
  let dst := resultRegion part
  match part with
  | .key => triton {
      r134_row = tl.arange($(rows))
      r134_col = tl.arange($(cols))
      r134_lane = tl.arange($(256))
      for r134_group in range($(1)) {
        r134_left = tl.load($(lhs) + (((((r134_row[:, None] * $(256)) + r134_lane[None, :]) % $(256)) * $(2048)) + (((((r134_row[:, None] * $(256)) + r134_lane[None, :]) / $(49152)) % $(8)) * $(256)) + ((((r134_row[:, None] * $(256)) + r134_lane[None, :]) / $(256)) % $(192))), dtype=tl.bfloat16)
        r134_right = tl.load($(rhs) + ((((((((((r134_lane[:, None] * $(512)) + r134_col[None, :]) / $(512)) % $(256)) * $(512)) + (((r134_lane[:, None] * $(512)) + r134_col[None, :]) % $(512))) / $(65536)) % $(2)) * $(65536)) + ((((((r134_lane[:, None] * $(512)) + r134_col[None, :]) / $(512)) % $(256)) % $(128)) * $(512)) + (((r134_lane[:, None] * $(512)) + r134_col[None, :]) % $(512))), dtype=tl.bfloat16)
        r134_value = tl.dot(r134_left, r134_right)
        r134_value = r134_value.to(tl.bfloat16)
        tl.store($(dst) + ((r134_group * $(786432)) + (r134_row[:, None] * $(512)) + r134_col[None, :]), r134_value)
      }
    }
  | .value => triton {
      r135_row = tl.arange($(rows))
      r135_col = tl.arange($(cols))
      r135_lane = tl.arange($(256))
      for r135_group in range($(1)) {
        r135_left = tl.load($(lhs) + (((((r135_row[:, None] * $(256)) + r135_lane[None, :]) % $(256)) * $(2048)) + (((((r135_row[:, None] * $(256)) + r135_lane[None, :]) / $(65536)) % $(8)) * $(256)) + ((((r135_row[:, None] * $(256)) + r135_lane[None, :]) / $(256)) % $(256))), dtype=tl.bfloat16)
        r135_right = tl.load($(rhs) + ((((((((((r135_lane[:, None] * $(512)) + r135_col[None, :]) / $(512)) % $(256)) * $(512)) + (((r135_lane[:, None] * $(512)) + r135_col[None, :]) % $(512))) / $(65536)) % $(2)) * $(65536)) + ((((((r135_lane[:, None] * $(512)) + r135_col[None, :]) / $(512)) % $(256)) % $(128)) * $(512)) + (((r135_lane[:, None] * $(512)) + r135_col[None, :]) % $(512))), dtype=tl.bfloat16)
        r135_value = tl.dot(r135_left, r135_right)
        r135_value = r135_value.to(tl.bfloat16)
        tl.store($(dst) + ((r135_group * $(1048576)) + (r135_row[:, None] * $(512)) + r135_col[None, :]), r135_value)
      }
    }

theorem source (part : Portion) :
    (code (rowCount part) 512 part).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset part)).take 4 := by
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
  reduction : s.regs .nat [256] (laneName part) = some (fun i => i.1.val)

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
  cases part <;> constructor <;> simp [prepare, rowName, colName, laneName, State.setReg]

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
    simp only [rowName, colName, laneName] at row col reduction
    refine ⟨?_,?_⟩
    swap
    simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,row,col,reduction,groupName,sourceRegion,resultRegion]
    try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word) (group : Nat) (axes : Axes rows cols part s)
    (b : RegionName→Nat) (rowsFit : rows ≤ rowCount part) (colsFit : cols ≤ 512) (groupZero : group = 0)
    (source0 : 524288 ≤ b (sourceRegion part)) (source1 : 131072 ≤ b "candidate_vto_copy_22")
    (out : rowCount part * 512 ≤ b (resultRegion part)) :
    Safety.traceSafeList (backend rest) b (groupCode rows cols part) (s.setReg (groupName part) .nat [] (fun _=>group)) := by
  subst group
  cases part <;> simp only [rowCount, sourceRegion, resultRegion] at rowsFit source0 out
  all_goals
    have row := axes.row
    have col := axes.col
    have reduction := axes.reduction
    simp only [rowName, colName, laneName] at row col reduction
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateWeightTile

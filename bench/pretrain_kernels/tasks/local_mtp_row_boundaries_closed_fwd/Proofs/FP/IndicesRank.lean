import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.SortBase

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped BigOperators


def indicesNames : SortRegisters :=
  ⟨"r3_z", "r3_lane", "r3_row_values", "r3_rank",
    "r3_other", "r3_selected", "r3_value", "r3_cutoff"⟩
def indicesRankHead (n : Nat) : List ComputeStmt := (originalSortIndicesWidth n).surfaceBody.take 4
def indicesRankLoop (n : Nat) : List ComputeStmt :=
  match ((originalSortIndicesWidth n).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []
def indicesAfterRank (n : Nat) : List ComputeStmt := (originalSortIndicesWidth n).surfaceBody.drop 5

def indicesRankProgram (n : Nat) : List ComputeStmt :=
  indicesRankHead n ++ [.forRangeDyn indicesNames.other (.constNat 0) (.constNat 127) (.constNat 1) (indicesRankLoop n)]

theorem indices_rank_split (n : Nat) :
    (originalSortIndicesWidth n).surfaceBody=indicesRankProgram n++indicesAfterRank n := rfl

def indicesRankSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (indicesRankHead n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [indicesRankHead,originalSortIndicesWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl

theorem indices_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (read : 127≤b "vwhere") : Safety.traceSafeList M b (indicesRankHead n) s := by
  simp [indicesRankHead,originalSortIndicesWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  intro j
  exact (Nat.mod_lt _ (by decide)).trans_le read

theorem indices_setup_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (words : SortInput s flags) :
    RankReady n indicesNames (indicesRankSetup n M s).val flags 0 := by
  constructor
  · exact words
  · simp [indicesRankSetup,indicesNames,State.setReg]
  · simp [indicesRankSetup,indicesNames,State.setReg]
  · simp [indicesRankSetup,indicesNames,State.setReg,integralMod]
    funext j
    exact words (laneMod j.2.1.val) |>.trans (congrArg (fun i=>Int.ofNat (marker flags i)) (laneMod_val j.2.1))
  · simp [indicesRankSetup,indicesNames,State.setReg]
    funext j
    simp [rankValues,rankPrefix]

def indicesRankStep {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (ready : RankReady n indicesNames s flags cur) :
    {t : State α // run M (indicesRankLoop n) (s.setReg indicesNames.other .nat [] (fun _=>cur))=some t} := by
  have data := ready.data
  have lane := ready.lane
  have rank := ready.rank
  dsimp [indicesNames] at data lane rank
  refine ⟨?_,?_⟩
  swap
  simp [indicesRankLoop,originalSortIndicesWidth,indicesNames,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,data,lane,rank]
  rfl

theorem indices_step_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (ready : RankReady n indicesNames s flags cur)
    (b : RegionName→Nat) (read : 127≤b "vwhere") :
    Safety.traceSafeList M b (indicesRankLoop n) (s.setReg indicesNames.other .nat [] (fun _=>cur)) := by
  have data := ready.data
  have lane := ready.lane
  have rank := ready.rank
  dsimp [indicesNames] at data lane rank
  simp [indicesRankLoop,originalSortIndicesWidth,indicesNames,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,data,lane,rank]
  exact (Nat.mod_lt _ (by decide)).trans_le read

theorem indices_step_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (ready : RankReady n indicesNames s flags cur) :
    RankReady n indicesNames (indicesRankStep n M s flags cur ready).val flags (cur+1) := by
  have data := ready.data
  have lane := ready.lane
  have row := ready.row
  dsimp [indicesNames] at data lane row
  constructor
  · exact ready.input
  · simp [indicesRankStep,indicesNames,State.setReg,row]
  · simp [indicesRankStep,indicesNames,State.setReg,lane]
  · simp [indicesRankStep,indicesNames,State.setReg,data]
  · simp [indicesRankStep,indicesNames,State.setReg]
    funext j
    have atOther := ready.input (laneMod cur)
    change (s.mem "vwhere" (cur%127)).read .int=Int.ofNat (marker flags (laneMod cur)) at atOther
    simp only [rankValues,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,atOther]
    simpa [Bool.or_eq_true,Bool.and_eq_true] using rank_arithmetic flags j.2.1 cur inside

theorem indices_ranks {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (words : SortInput s flags) (b : RegionName→Nat) (read : 127≤b "vwhere") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (indicesRankProgram n) s t ∧ RankReady n indicesNames t flags 127 ∧ t.mem=s.mem := by
  let setup := indicesRankSetup n M s
  have ready : RankReady n indicesNames setup.val flags 0 := indices_setup_ready n M s flags words
  have next (cur : Nat) (z : State α) (inside : cur<127) (ok : RankReady n indicesNames z flags cur) :
      ∃ t, run M (indicesRankLoop n) (z.setReg indicesNames.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (indicesRankLoop n) (z.setReg indicesNames.other .nat [] (fun _=>cur)) ∧
        RankReady n indicesNames t flags (cur+1) ∧ t.mem=z.mem :=
    ⟨(indicesRankStep n M z flags cur ok).val,(indicesRankStep n M z flags cur ok).property,
      indices_step_safe n M z flags cur ok b read,indices_step_ready n M z flags cur inside ok,rfl⟩
  obtain ⟨t,ran,safe,regs,mem⟩ := run_range M b indicesNames.other (indicesRankLoop n) 127
    (fun cur z=>RankReady n indicesNames z flags cur) next 0 (by decide) setup.val ready
  exact ⟨t,VeriTile.Triton.FP.StableTopKScratch.Trace.concat ⟨setup.property,indices_setup_safe n M s b read⟩ (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe),regs,mem⟩

#axiomsClean indices_ranks

end
end VeriTile.Triton.FP.MTPBoundary

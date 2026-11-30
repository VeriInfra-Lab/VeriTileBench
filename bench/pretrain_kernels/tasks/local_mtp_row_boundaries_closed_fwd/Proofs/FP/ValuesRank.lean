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


def valuesNames : SortRegisters :=
  ⟨"r2_z", "r2_lane", "r2_row_values", "r2_rank",
    "r2_other", "r2_selected", "r2_value", "r2_cutoff"⟩
def valuesRankHead (n : Nat) : List ComputeStmt := (originalSortValuesWidth n).surfaceBody.take 4
def valuesRankLoop (n : Nat) : List ComputeStmt :=
  match ((originalSortValuesWidth n).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []
def valuesAfterRank (n : Nat) : List ComputeStmt := (originalSortValuesWidth n).surfaceBody.drop 5

def valuesRankProgram (n : Nat) : List ComputeStmt :=
  valuesRankHead n ++ [.forRangeDyn valuesNames.other (.constNat 0) (.constNat 127) (.constNat 1) (valuesRankLoop n)]

theorem values_rank_split (n : Nat) :
    (originalSortValuesWidth n).surfaceBody=valuesRankProgram n++valuesAfterRank n := rfl

def valuesRankSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (valuesRankHead n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [valuesRankHead,originalSortValuesWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl

theorem values_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (read : 127≤b "vwhere") : Safety.traceSafeList M b (valuesRankHead n) s := by
  simp [valuesRankHead,originalSortValuesWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  intro j
  exact (Nat.mod_lt _ (by decide)).trans_le read

theorem values_setup_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (words : SortInput s flags) :
    RankReady n valuesNames (valuesRankSetup n M s).val flags 0 := by
  constructor
  · exact words
  · simp [valuesRankSetup,valuesNames,State.setReg]
  · simp [valuesRankSetup,valuesNames,State.setReg]
  · simp [valuesRankSetup,valuesNames,State.setReg,integralMod]
    funext j
    exact words (laneMod j.2.1.val) |>.trans (congrArg (fun i=>Int.ofNat (marker flags i)) (laneMod_val j.2.1))
  · simp [valuesRankSetup,valuesNames,State.setReg]
    funext j
    simp [rankValues,rankPrefix]

def valuesRankStep {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (ready : RankReady n valuesNames s flags cur) :
    {t : State α // run M (valuesRankLoop n) (s.setReg valuesNames.other .nat [] (fun _=>cur))=some t} := by
  have data := ready.data
  have lane := ready.lane
  have rank := ready.rank
  dsimp [valuesNames] at data lane rank
  refine ⟨?_,?_⟩
  swap
  simp [valuesRankLoop,originalSortValuesWidth,valuesNames,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,data,lane,rank]
  rfl

theorem values_step_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (ready : RankReady n valuesNames s flags cur)
    (b : RegionName→Nat) (read : 127≤b "vwhere") :
    Safety.traceSafeList M b (valuesRankLoop n) (s.setReg valuesNames.other .nat [] (fun _=>cur)) := by
  have data := ready.data
  have lane := ready.lane
  have rank := ready.rank
  dsimp [valuesNames] at data lane rank
  simp [valuesRankLoop,originalSortValuesWidth,valuesNames,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,data,lane,rank]
  exact (Nat.mod_lt _ (by decide)).trans_le read

theorem values_step_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (ready : RankReady n valuesNames s flags cur) :
    RankReady n valuesNames (valuesRankStep n M s flags cur ready).val flags (cur+1) := by
  have data := ready.data
  have lane := ready.lane
  have row := ready.row
  dsimp [valuesNames] at data lane row
  constructor
  · exact ready.input
  · simp [valuesRankStep,valuesNames,State.setReg,row]
  · simp [valuesRankStep,valuesNames,State.setReg,lane]
  · simp [valuesRankStep,valuesNames,State.setReg,data]
  · simp [valuesRankStep,valuesNames,State.setReg]
    funext j
    have atOther := ready.input (laneMod cur)
    change (s.mem "vwhere" (cur%127)).read .int=Int.ofNat (marker flags (laneMod cur)) at atOther
    simp only [rankValues,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,atOther]
    simpa [Bool.or_eq_true,Bool.and_eq_true] using rank_arithmetic flags j.2.1 cur inside

theorem values_ranks {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (words : SortInput s flags) (b : RegionName→Nat) (read : 127≤b "vwhere") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (valuesRankProgram n) s t ∧ RankReady n valuesNames t flags 127 ∧ t.mem=s.mem := by
  let setup := valuesRankSetup n M s
  have ready : RankReady n valuesNames setup.val flags 0 := values_setup_ready n M s flags words
  have next (cur : Nat) (z : State α) (inside : cur<127) (ok : RankReady n valuesNames z flags cur) :
      ∃ t, run M (valuesRankLoop n) (z.setReg valuesNames.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (valuesRankLoop n) (z.setReg valuesNames.other .nat [] (fun _=>cur)) ∧
        RankReady n valuesNames t flags (cur+1) ∧ t.mem=z.mem :=
    ⟨(valuesRankStep n M z flags cur ok).val,(valuesRankStep n M z flags cur ok).property,
      values_step_safe n M z flags cur ok b read,values_step_ready n M z flags cur inside ok,rfl⟩
  obtain ⟨t,ran,safe,regs,mem⟩ := run_range M b valuesNames.other (valuesRankLoop n) 127
    (fun cur z=>RankReady n valuesNames z flags cur) next 0 (by decide) setup.val ready
  exact ⟨t,VeriTile.Triton.FP.StableTopKScratch.Trace.concat ⟨setup.property,values_setup_safe n M s b read⟩ (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe),regs,mem⟩

#axiomsClean values_ranks

end
end VeriTile.Triton.FP.MTPBoundary

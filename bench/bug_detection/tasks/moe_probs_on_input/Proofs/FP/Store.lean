import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Projection
import bench.support.FP.SiluExpansion

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.moe_probs_on_input
open VeriTile.Triton.FP.MoETopKRenorm (Axes p32 emptyLoop expertOffset expert_offset_injective)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6100000
set_option linter.unusedSimpArgs false

def previousTile (s : State Carrier) (token : Nat) : Values Carrier .bf16 [1,2048] :=
  fun i => (s.mem "out" (expertOffset token i)).read .bf16

def combineTiles (M : Algebra Carrier) (a b : Values Carrier .bf16 [1,2048]) :
    Values Carrier .bf16 [1,2048] :=
  fun i => M.cast none .bf16 .bf16 (M.binary p32 .bf16 .add (a i) (b i))

def storeValues (M : Algebra Carrier) (s : State Carrier) (token : Nat)
    (delta : Values Carrier .bf16 [1,2048]) : Values Carrier .bf16 [1,2048] :=
  combineTiles M (previousTile s token) delta

def registersForStore (s : State Carrier) (token : Nat)
    (new : Values Carrier .bf16 [1,2048]) : State Carrier :=
  (s.setReg "out" .bf16 [1,2048] (previousTile s token)).setReg "y" .bf16 [1,2048] new

def writeRow (s : State Carrier) (token : Nat) (vals : Values Carrier .bf16 [1,2048]) : State Carrier :=
  (TileShape.allIndices [1,2048]).foldl
    (fun t i=>t.write "out" (expertOffset token i) (Cell.mk .bf16 (vals i))) s

def stored (M : Algebra Carrier) (s : State Carrier) (token : Nat)
    (delta : Values Carrier .bf16 [1,2048]) : State Carrier :=
  let vals := storeValues M s token delta
  writeRow (registersForStore s token vals) token vals

theorem row_run (M : Algebra Carrier) (s : State Carrier) (token : Nat)
    (delta : Values Carrier .bf16 [1,2048])
    (hh : s.regs .nat [2048] "h"=some (fun i=>i.1.val))
    (ht : s.regs .nat [] "token"=some (fun _=>token))
    (hy : s.regs .bf16 [1,2048] "y"=some delta) :
    run M storeCode s=some (stored M s token delta) := by
  simp [storeCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,
    Broadcast.leftIndex,Broadcast.rightIndex,ComputeDType.eraseDType,TileShape.axisDim,
    hh,ht,hy,stored,writeRow,registersForStore,storeValues,previousTile,combineTiles,expertOffset,
    store,State.scatter_regs,toFloat,ofFloat,Function.comp_apply] <;> rfl

theorem row_safe (M : Algebra Carrier) (s : State Carrier) (token : Nat) (tokenInside : token<16)
    (b : RegionName → Nat) (bound : 32768≤b "out") (delta : Values Carrier .bf16 [1,2048])
    (hh : s.regs .nat [2048] "h"=some (fun i=>i.1.val))
    (ht : s.regs .nat [] "token"=some (fun _=>token))
    (hy : s.regs .bf16 [1,2048] "y"=some delta) :
    Safety.traceSafeList M b storeCode s := by
  simp [storeCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
    ComputeDType.eraseDType,TileShape.axisDim,hh,ht,hy,store,State.scatter_regs]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; have hi:=i.isLt; exact Nat.lt_of_lt_of_le (by omega) bound)
    | (intro i j; have hi:=i.isLt; have hj:=j.isLt; exact Nat.lt_of_lt_of_le (by omega) bound)

theorem down_axes (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier)
    (token slot : Nat) (ready : Axes s) : Axes (downState M dot s token slot) := by
  let fifth := activated_axes M dot s token slot ready
  constructor <;> simp [downState,projectDownState,State.setReg,fifth.tokens,fifth.hidden,
    fifth.experts,fifth.slots,fifth.intermediate]

theorem down_token (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier)
    (token slot : Nat) (ready : s.regs .nat [] "token"=some (fun _=>token)) :
    (downState M dot s token slot).regs .nat [] "token"=some (fun _=>token) := by
  simp [downState,projectDownState,activated,projected,expertPointwiseState,expertDotsState,
    projectedInputs,picked,State.setReg,ready]

theorem down_delta (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    (downState M dot s token slot).regs .bf16 [1,2048] "y"=some (inputDelta M dot s token slot) := rfl

theorem row_result (M : Algebra Carrier) (s : State Carrier) (token : Nat)
    (delta : Values Carrier .bf16 [1,2048]) (column : Fin 2048) :
    (stored M s token delta).mem "out" (token*2048+column.val)=
      Cell.mk .bf16 (storeValues M s token delta (0,column,PUnit.unit)) :=
  State.scatter_readback "out" (expertOffset token) (fun i=>Cell.mk .bf16 (storeValues M s token delta i))
    (registersForStore s token (storeValues M s token delta)) (0,column,PUnit.unit) (expert_offset_injective token)

theorem row_frame (M : Algebra Carrier) (s : State Carrier) (token : Nat)
    (delta : Values Carrier .bf16 [1,2048]) (r : RegionName) (i : Nat)
    (outside : r≠"out" ∨ ∀ j : Fin 2048, i≠token*2048+j.val) :
    (stored M s token delta).mem r i=s.mem r i := by
  unfold stored writeRow
  apply State.scatter_frame
  exact outside.imp_right fun h j _=>h j.2.1

theorem row_regs (M : Algebra Carrier) (s : State Carrier) (token : Nat)
    (delta : Values Carrier .bf16 [1,2048]) (ready : Axes s) :
    Axes (stored M s token delta) := by
  constructor <;> simp [stored,writeRow,registersForStore,State.scatter_regs,State.setReg,
    ready.tokens,ready.hidden,ready.experts,ready.slots,ready.intermediate]

#axiomsClean row_run
#axiomsClean row_safe
#axiomsClean row_result
#axiomsClean row_frame
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput

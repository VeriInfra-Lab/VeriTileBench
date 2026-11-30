import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Loads
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertAlgebra

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.moe_probs_on_input
open VeriTile.Triton.FP.MoETopKRenorm (Axes p32 gateInput downInput safe_pure_list emptyLoop siluWith activationWith)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] List.finRange TileShape.allIndices

def castDot (M : Algebra Carrier) (dot : Generic.DotOracle) {a b c : Nat}
    (x : Values Carrier .bf16 [a,b]) (y : Values Carrier .bf16 [b,c]) : Values Carrier .bf16 [a,c] :=
  fun i => M.cast none .fp32 .bf16 (dot x y i)

def expertDotsState (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier)
    (x : Values Carrier .bf16 [1,2048]) (g u : Values Carrier .bf16 [2048,640]) : State Carrier :=
  (s.setReg "g" .bf16 [1,640] (castDot M dot x g)).setReg "u" .bf16 [1,640] (castDot M dot x u)

def expertPointwiseState (M : Algebra Carrier) (s : State Carrier)
    (g u : Values Carrier .bf16 [1,640]) : State Carrier :=
  (s.setReg "a" .bf16 [1,640] (fun i => siluWith M (g i))).setReg
    "act" .bf16 [1,640] (fun i => activationWith M (g i) (u i))

def projectDownState (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (slot : Nat)
    (act : Values Carrier .bf16 [1,640]) : State Carrier :=
  (s.setReg "wd" .bf16 [640,2048] (downInput s.mem slot)).setReg
    "y" .bf16 [1,2048] (castDot M dot act (downInput s.mem slot))

def gateTile (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    Values Carrier .bf16 [1,640] :=
  castDot M dot (weightedInput M s token slot) (gateInput s.mem "gate" slot)

def upTile (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    Values Carrier .bf16 [1,640] :=
  castDot M dot (weightedInput M s token slot) (gateInput s.mem "up" slot)

def inputActivation (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    Values Carrier .bf16 [1,640] :=
  fun i=>activationWith M (gateTile M dot s token slot i) (upTile M dot s token slot i)

def inputDelta (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    Values Carrier .bf16 [1,2048] :=
  castDot M dot (inputActivation M dot s token slot) (downInput s.mem slot)

def projected (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) : State Carrier :=
  let mid := projectedInputs (picked M s token slot) slot
  expertDotsState M dot mid (weightedInput M s token slot) (gateInput s.mem "gate" slot) (gateInput s.mem "up" slot)

def activated (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) : State Carrier :=
  expertPointwiseState M (projected M dot s token slot) (gateTile M dot s token slot) (upTile M dot s token slot)

def downState (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) : State Carrier :=
  projectDownState M dot (activated M dot s token slot) slot (inputActivation M dot s token slot)

theorem active_memory (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    (activated M dot s token slot).mem=s.mem := rfl

theorem activated_axes (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier)
    (token slot : Nat) (ready : Axes s) : Axes (activated M dot s token slot) := by
  constructor <;> simp [activated,projected,expertPointwiseState,expertDotsState,projectedInputs,picked,State.setReg,
    ready.tokens,ready.hidden,ready.experts,ready.slots,ready.intermediate]

theorem active_expert (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    (activated M dot s token slot).regs .nat [] "expert"=some (fun _=>slot) := rfl

theorem active_value (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) (token slot : Nat) :
    (activated M dot s token slot).regs .bf16 [1,640] "act"=some (inputActivation M dot s token slot) := rfl

theorem run_activation (M : Algebra Carrier) (dot : Generic.DotOracle) (ok : Generic.DotSupport M dot)
    (s : State Carrier) (token slot : Nat) :
    run M activationCode (projectedInputs (picked M s token slot) slot)=some (activated M dot s token slot) := by
  have dots (p : Option ComputeDType) (x : Values Carrier .bf16 [1,2048])
      (g : Values Carrier .bf16 [2048,640]) :
      M.dotTyped p .bf16 .bf16 .fp32 {} (batch := []) x g = some (dot x g) := ok p x g
  simp [activationCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,
    ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    Option.bind,Option.map,numeric,bop,ofFloat,toFloat,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,projectedInputs,picked,activated,projected,
    expertDotsState,expertPointwiseState,gateTile,upTile,castDot,siluWith,activationWith,dots]
  try rfl

theorem run_down (M : Algebra Carrier) (dot : Generic.DotOracle) (ok : Generic.DotSupport M dot)
    (s : State Carrier) (token slot : Nat) (ready : Axes s) :
    run M downCode (activated M dot s token slot)=some (downState M dot s token slot) := by
  have axes := activated_axes M dot s token slot ready
  have expert := active_expert M dot s token slot
  have act := active_value M dot s token slot
  have dots (p : Option ComputeDType) (x : Values Carrier .bf16 [1,640])
      (g : Values Carrier .bf16 [640,2048]) :
      M.dotTyped p .bf16 .bf16 .fp32 {} (batch := []) x g = some (dot x g) := ok p x g
  simp [downCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,
    ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    Option.bind,Option.map,numeric,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,axes.hidden,axes.intermediate,expert,act,
    downState,projectDownState,castDot,downInput,dots]
  try rfl

theorem activation_safe (M : Algebra Carrier) (b : RegionName → Nat) (s : State Carrier) :
    Safety.traceSafeList M b activationCode s := by
  apply safe_pure_list
  intro stmt member
  simp [activationCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,
    ComputeKernel.surfaceBody,List.mem_cons] at member
  rcases member with eq | eq | eq | eq <;> intro initial <;>
    simp [eq,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def]

theorem down_safe (M : Algebra Carrier) (dot : Generic.DotOracle) (ok : Generic.DotSupport M dot)
    (b : RegionName → Nat) (s : State Carrier) (token slot : Nat)
    (slotInside : slot<6) (hd : 167772160≤b "down") (ready : Axes s) :
    Safety.traceSafeList M b downCode (activated M dot s token slot) := by
  let a := activated M dot s token slot
  have ax := activated_axes M dot s token slot ready
  have expert := active_expert M dot s token slot
  have act := active_value M dot s token slot
  simp [downCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeMask,Safety.safeAddress,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
    ComputeDType.eraseDType,TileShape.axisDim,ax.hidden,ax.intermediate,expert,act]
  erw [ok p32 (inputActivation M dot s token slot) (downInput a.mem slot)]
  simp only [Option.bind,and_true]
  all_goals first
    | exact True.intro
    | (intro i j; have a := i.isLt; have z := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hd)

#axiomsClean run_activation
#axiomsClean down_safe
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput

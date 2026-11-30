import bench.bug_detection.tasks.moe__s16.Proofs.FP.GateSplit
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertExecution
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertAlgebra
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (p32 siluWith activationWith)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

def activationCode (packed : Bool) (tokens : Nat) :=
  if packed then ((projectionTail Bool.true tokens).drop 8).take 3
  else ((projectionTail Bool.false tokens).drop 4).take 2

def downProjectionCode (packed : Bool) (tokens : Nat) :=
  if packed then ((projectionTail Bool.true tokens).drop 11).take 2
  else ((projectionTail Bool.false tokens).drop 6).take 3

def storeCode (packed : Bool) (tokens : Nat) :=
  if packed then (projectionTail Bool.true tokens).drop 13
  else (projectionTail Bool.false tokens).drop 9

theorem projection_parts_original (tokens : Nat) :
    projectionCode Bool.false tokens tokens = projectionInput tokens ++ gateCodeOriginal tokens ++
      activationCode Bool.false tokens ++ downProjectionCode Bool.false tokens ++ storeCode Bool.false tokens := rfl

theorem projection_parts_packed (tokens : Nat) :
    projectionCode Bool.true tokens tokens = projectionInput tokens ++ packedInputCode tokens ++ gateDotAndSplit tokens ++
      activationCode Bool.true tokens ++ downProjectionCode Bool.true tokens ++ storeCode Bool.true tokens := rfl

def scaledLane (M : Algebra Carrier) (narrow word : Carrier) : Carrier :=
  M.cast none .real .bf16 (M.binary p32 .real .mul (M.cast p32 .bf16 .real narrow) word)

def activeTile (M : Algebra Carrier) (tokens : Nat)
    (g u : Values Carrier .bf16 [tokens,640]) : Values Carrier .bf16 [tokens,640] :=
  fun i=>activationWith M (g i) (u i)

def weightedTile (M : Algebra Carrier) {width : Nat} (tokens : Nat)
    (a : Values Carrier .bf16 [tokens,width]) (w : Values Carrier .real [tokens,1]) :
    Values Carrier .bf16 [tokens,width] :=
  fun i=>scaledLane M (a i) (w (i.1,0,PUnit.unit))

def activationState (M : Algebra Carrier) (packed : Bool) (tokens : Nat)
    (g u : Values Carrier .bf16 [tokens,640]) (w : Values Carrier .real [tokens,1])
    (s : State Carrier) : State Carrier :=
  let first := s.setReg "a" .bf16 [tokens,640] (fun i=>siluWith M (g i))
  let second := first.setReg "act" .bf16 [tokens,640] (activeTile M tokens g u)
  if packed then second.setReg "act" .bf16 [tokens,640] (weightedTile M tokens (activeTile M tokens g u) w)
  else second

theorem activation_trace (M : Algebra Carrier) (packed : Bool) (tokens : Nat)
    (g u : Values Carrier .bf16 [tokens,640]) (w : Values Carrier .real [tokens,1])
    (s : State Carrier)
    (rg : s.regs .bf16 [tokens,640] "g"=some g) (ru : s.regs .bf16 [tokens,640] "u"=some u)
    (rwgt : s.regs .real [tokens,1] "weight"=some w) (b : RegionName→Nat) :
    Trace M b (activationCode packed tokens) s (activationState M packed tokens g u w s) := by
  constructor
  · cases packed <;>
      simp [activationCode,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,candidateTemplate,
        ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,
        State.setReg,numeric,bop,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
        rg,ru,rwgt,activationState,siluWith,activationWith,activeTile,weightedTile,scaledLane,toFloat,ofFloat,
        Function.comp_apply,p32] <;> rfl
  · cases packed <;>
      simp [activationCode,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,candidateTemplate,
        ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
        Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,run,step,evalExpr,evalComputeOp,evalOp_unfold,
        Option.bind,Option.map,State.setReg,rg,ru,rwgt]

#axiomsClean projection_parts_original
#axiomsClean projection_parts_packed
#axiomsClean activation_trace
end
end VeriTile.Triton.FP.MoEPacked

import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.Flavor
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FusedRouteBias.Rows17
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Agree)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def indexPutCandidate (n : Nat) : Flavor → ComputeKernel
  | .simple =>
    let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
    let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
    triton {
      r3_z = tl.arange($(n))
      r3_value = 0.0
      for r3_lane in range($(8)) {
        r3_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r3_lane % $(8)), dtype=tl.int64) == r3_z, (0.05 + r3_lane * 0.004285714285714286), r3_value)
      }
      r3_value = r3_value.to(tl.float32)
      r3_value = tl.broadcast_to(r3_value, [$(n)])
      tl.store($(candidate_vindex_put_ptr) + r3_z, r3_value)
    }
  | .optimized =>
    let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
    let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
    triton {
      r3_z = tl.arange($(n))
      r3_value = 0.0
      for r3_lane in range($(16)) {
        r3_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r3_lane % $(16)), dtype=tl.int64) == r3_z, (0.05 + r3_lane * 0.002), r3_value)
      }
      r3_value = r3_value.to(tl.float32)
      r3_value = tl.broadcast_to(r3_value, [$(n)])
      tl.store($(candidate_vindex_put_ptr) + r3_z, r3_value)
    }

def indexPutCandidateHead (n : Nat) (flavor : Flavor) := (indexPutCandidate n flavor).surfaceBody.take 2

def indexPutCandidateBody (n : Nat) (flavor : Flavor) :=
  match ((indexPutCandidate n flavor).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

def indexPutCandidateTail (n : Nat) (flavor : Flavor) := (indexPutCandidate n flavor).surfaceBody.drop 3

theorem index_put_candidate_parts (n : Nat) (flavor : Flavor) :
    (indexPutCandidate n flavor).surfaceBody=indexPutCandidateHead n flavor++
      [.forRangeDyn "r3_lane" (.constNat 0) (.constNat flavor.lanes) (.constNat 1) (indexPutCandidateBody n flavor)]++
      indexPutCandidateTail n flavor := by cases flavor <;> rfl

structure IndexPutCandidateReady (rest : Algebra Value32) (n : Nat) (s : State Value32) : Prop where
  lanes : s.regs .nat [n] "r3_z"=some (fun j=>j.1.val)
  zero : s.regs .real [] "r3_value"=some (fun _=>(selected rest).literal none .real 0.0)

def indexPutCandidateStart (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32) :
    {t : State Value32 // run (selected rest) (indexPutCandidateHead n flavor) s=some t} := by
  cases flavor <;>
    (refine ⟨?_,?_⟩
     swap
     simp [indexPutCandidateHead,indexPutCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
         State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
         Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
     rfl)

theorem index_put_candidate_start_ready (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32) :
    IndexPutCandidateReady rest n (indexPutCandidateStart rest n flavor s).val := by
  cases flavor <;> constructor <;> simp [indexPutCandidateStart,State.setReg,ofFloat,toFloat]

theorem index_put_candidate_start_safe (rest : Algebra Value32) (n : Nat) (flavor : Flavor)
    (s : State Value32) (b : RegionName→Nat) :
    Safety.traceSafeList (selected rest) b (indexPutCandidateHead n flavor) s := by
  cases flavor <;> simp [indexPutCandidateHead,indexPutCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def]

def indexPutCandidateStep (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32)
    (k : Nat) (ready : IndexPutCandidateReady rest n s) :
    {t : State Value32 // run (selected rest) (indexPutCandidateBody n flavor)
      (s.setReg "r3_lane" .nat [] (fun _=>k))=some t} := by
  cases flavor <;>
    (refine ⟨?_,?_⟩
     swap
     simp [indexPutCandidateBody,indexPutCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
         State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
         Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.zero]
     rfl)

theorem index_put_candidate_scalar_missing (rest : Algebra Value32)
    (n : Nat) (flavor : Flavor) (s : State Value32) (k : Nat) (ready : IndexPutCandidateReady rest n s) :
    ((indexPutCandidateStep rest n flavor s k ready).val).regs .real [] "r3_value"=none := by
  cases flavor <;> simp [indexPutCandidateStep,State.setReg,ready.lanes,ready.zero]

theorem index_put_candidate_next_step_failure (rest : Algebra Value32)
    (n : Nat) (flavor : Flavor) (s : State Value32) (k : Nat)
    (missing : s.regs .real [] "r3_value"=none) :
    run (selected rest) (indexPutCandidateBody n flavor)
      (s.setReg "r3_lane" .nat [] (fun _=>k))=none := by
  cases flavor <;> simp [indexPutCandidateBody,indexPutCandidate,ComputeKernel.surfaceBody,run,step,
    evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,missing]
  all_goals cases s.regs .nat [n] "r3_z" <;> rfl

theorem index_put_candidate_step_safe (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32)
    (k : Nat) (ready : IndexPutCandidateReady rest n s) (b : RegionName→Nat)
    (bound : flavor.lanes≤b "candidate_vremainder") :
    Safety.traceSafeList (selected rest) b (indexPutCandidateBody n flavor)
      (s.setReg "r3_lane" .nat [] (fun _=>k)) := by
  cases flavor <;> simp [indexPutCandidateBody,indexPutCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,ready.lanes,ready.zero,Flavor.lanes,integralMod] at *
  all_goals exact (Nat.mod_lt _ (by decide)).trans_le bound

#axiomsClean index_put_candidate_start_ready
#axiomsClean index_put_candidate_start_safe
#axiomsClean index_put_candidate_scalar_missing
#axiomsClean index_put_candidate_next_step_failure
#axiomsClean index_put_candidate_step_safe
end
end VeriTile.Triton.FP.FusedRouteBias.Rows17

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

def indexPutOriginal (n : Nat) : Flavor → ComputeKernel
  | .simple =>
    let vremainder_ptr : RegionName := "vremainder"
    let vindex_put_ptr : RegionName := "vindex_put"
    triton {
      r4_z = tl.arange($(n))
      r4_value = 0.0
      for r4_lane in range($(8)) {
        r4_value = tl.where(tl.load($(vremainder_ptr) + (r4_lane % $(8)), dtype=tl.int64) == r4_z, (0.05 + r4_lane * 0.004285714285714286), r4_value)
      }
      r4_value = r4_value.to(tl.float32)
      r4_value = tl.broadcast_to(r4_value, [$(n)])
      tl.store($(vindex_put_ptr) + r4_z, r4_value)
    }
  | .optimized =>
    let vremainder_ptr : RegionName := "vremainder"
    let vindex_put_ptr : RegionName := "vindex_put"
    triton {
      r4_z = tl.arange($(n))
      r4_value = 0.0
      for r4_lane in range($(16)) {
        r4_value = tl.where(tl.load($(vremainder_ptr) + (r4_lane % $(16)), dtype=tl.int64) == r4_z, (0.05 + r4_lane * 0.002), r4_value)
      }
      r4_value = r4_value.to(tl.float32)
      r4_value = tl.broadcast_to(r4_value, [$(n)])
      tl.store($(vindex_put_ptr) + r4_z, r4_value)
    }

def indexPutOriginalHead (n : Nat) (flavor : Flavor) := (indexPutOriginal n flavor).surfaceBody.take 2

def indexPutOriginalBody (n : Nat) (flavor : Flavor) :=
  match ((indexPutOriginal n flavor).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

def indexPutOriginalTail (n : Nat) (flavor : Flavor) := (indexPutOriginal n flavor).surfaceBody.drop 3

theorem index_put_original_parts (n : Nat) (flavor : Flavor) :
    (indexPutOriginal n flavor).surfaceBody=indexPutOriginalHead n flavor++
      [.forRangeDyn "r4_lane" (.constNat 0) (.constNat flavor.lanes) (.constNat 1) (indexPutOriginalBody n flavor)]++
      indexPutOriginalTail n flavor := by cases flavor <;> rfl

structure IndexPutOriginalReady (rest : Algebra Value32) (n : Nat) (s : State Value32) : Prop where
  lanes : s.regs .nat [n] "r4_z"=some (fun j=>j.1.val)
  zero : s.regs .real [] "r4_value"=some (fun _=>(selected rest).literal none .real 0.0)

def indexPutOriginalStart (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32) :
    {t : State Value32 // run (selected rest) (indexPutOriginalHead n flavor) s=some t} := by
  cases flavor <;>
    (refine ⟨?_,?_⟩
     swap
     simp [indexPutOriginalHead,indexPutOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
         State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
         Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
     rfl)

theorem index_put_original_start_ready (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32) :
    IndexPutOriginalReady rest n (indexPutOriginalStart rest n flavor s).val := by
  cases flavor <;> constructor <;> simp [indexPutOriginalStart,State.setReg,ofFloat,toFloat]

theorem index_put_original_start_safe (rest : Algebra Value32) (n : Nat) (flavor : Flavor)
    (s : State Value32) (b : RegionName→Nat) :
    Safety.traceSafeList (selected rest) b (indexPutOriginalHead n flavor) s := by
  cases flavor <;> simp [indexPutOriginalHead,indexPutOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def]

def indexPutOriginalStep (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32)
    (k : Nat) (ready : IndexPutOriginalReady rest n s) :
    {t : State Value32 // run (selected rest) (indexPutOriginalBody n flavor)
      (s.setReg "r4_lane" .nat [] (fun _=>k))=some t} := by
  cases flavor <;>
    (refine ⟨?_,?_⟩
     swap
     simp [indexPutOriginalBody,indexPutOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
         State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
         Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.zero]
     rfl)

theorem index_put_original_scalar_missing (rest : Algebra Value32)
    (n : Nat) (flavor : Flavor) (s : State Value32) (k : Nat) (ready : IndexPutOriginalReady rest n s) :
    ((indexPutOriginalStep rest n flavor s k ready).val).regs .real [] "r4_value"=none := by
  cases flavor <;> simp [indexPutOriginalStep,State.setReg,ready.lanes,ready.zero]

theorem index_put_original_next_step_failure (rest : Algebra Value32)
    (n : Nat) (flavor : Flavor) (s : State Value32) (k : Nat)
    (missing : s.regs .real [] "r4_value"=none) :
    run (selected rest) (indexPutOriginalBody n flavor)
      (s.setReg "r4_lane" .nat [] (fun _=>k))=none := by
  cases flavor <;> simp [indexPutOriginalBody,indexPutOriginal,ComputeKernel.surfaceBody,run,step,
    evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,missing]
  all_goals cases s.regs .nat [n] "r4_z" <;> rfl

theorem index_put_original_step_safe (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32)
    (k : Nat) (ready : IndexPutOriginalReady rest n s) (b : RegionName→Nat)
    (bound : flavor.lanes≤b "vremainder") :
    Safety.traceSafeList (selected rest) b (indexPutOriginalBody n flavor)
      (s.setReg "r4_lane" .nat [] (fun _=>k)) := by
  cases flavor <;> simp [indexPutOriginalBody,indexPutOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,ready.lanes,ready.zero,Flavor.lanes,integralMod] at *
  all_goals exact (Nat.mod_lt _ (by decide)).trans_le bound

#axiomsClean index_put_original_start_ready
#axiomsClean index_put_original_start_safe
#axiomsClean index_put_original_scalar_missing
#axiomsClean index_put_original_next_step_failure
#axiomsClean index_put_original_step_safe
end
end VeriTile.Triton.FP.FusedRouteBias.Rows17

import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.ScatterWords
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.RouterScratch (readIndex address_bound)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def maskCandidate (n : Nat) : ComputeKernel :=
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.broadcast_to(false, [$(n)])
    for r6_lane in range($(16)) {
      r6_value = tl.where(tl.load($(candidate_vsort_index_ptr) + ((((r6_z / $(128)) % $(256)) * $(128)) + (r6_lane % $(128))), dtype=tl.int64) == tl.cast((r6_z % $(128)), tl.int64), true, r6_value)
    }
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_vscatter_ptr) + r6_z, r6_value)
  }

theorem maskCandidate_exact : maskCandidate 32768=candidate6 := rfl

def setupCandidate (n : Nat) := (maskCandidate n).surfaceBody.take 2
def loopCandidate (n : Nat) :=
  match ((maskCandidate n).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

def publishCandidate (n : Nat) := (maskCandidate n).surfaceBody.drop 3

private theorem parts (n : Nat) : (maskCandidate n).surfaceBody=setupCandidate n ++
    [.forRangeDyn "r6_lane" (.constNat 0) (.constNat 16) (.constNat 1) (loopCandidate n)] ++ publishCandidate n := rfl

def accCandidate (indices : SelectedIndex) (n k : Nat) : Values Value32 .bool [n] :=
  fun i=>picked indices i.1.val k

structure ReadyCandidate (n : Nat) (s : State Value32) (acc : Values Value32 .bool [n]) : Prop where
  lanes : s.regs .nat [n] "r6_z"=some (fun i=>i.1.val)
  accum : s.regs .bool [n] "r6_value"=some acc

def maskCandidateSetup (rest : Algebra Value32) (n : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (setupCandidate n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [setupCandidate,maskCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

private theorem mask_setup_mem (rest : Algebra Value32) (n : Nat) (s : State Value32) :
    (maskCandidateSetup rest n s).val.mem=s.mem := rfl

private theorem mask_setup_ready (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (indices : SelectedIndex)
    : ReadyCandidate n (maskCandidateSetup rest n s).val (accCandidate indices n 0) := by
  constructor
  · simp [maskCandidateSetup,State.setReg]
  · simp [maskCandidateSetup,State.setReg,accCandidate,picked,selectionWord,integralMod,integralFloorDiv]
    rfl

private theorem mask_setup_safe (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList (selected rest) bounds (setupCandidate n) s := by
  simp [setupCandidate,maskCandidate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,State.scatter_regs,integralMod,integralFloorDiv]

def maskCandidateStep (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (k : Nat) (ready : ReadyCandidate n s a) :
    {t : State Value32 // run (selected rest) (loopCandidate n)
      (s.setReg "r6_lane" .nat [] (fun _=>k))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate,maskCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

private theorem loop_ready (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (indices : SelectedIndex) (k : Nat) (ready : ReadyCandidate n s (accCandidate indices n k))
    (agree : ∀ i : Fin 32768, (s.mem "candidate_vsort_index" i.val).read .int=indices i) :
    ReadyCandidate n (maskCandidateStep rest n s (accCandidate indices n k) k ready).val
      (accCandidate indices n (k+1)) := by
  constructor
  · simp [maskCandidateStep,State.setReg,ready.lanes,ready.accum]
  · simp [maskCandidateStep,State.setReg,ready.lanes,ready.accum]
    funext i
    have x := agree ⟨readIndex 128 256 i.1.val k,address_bound i.1.val k⟩
    simp only [readIndex,Fin.val_mk] at x
    simp [accCandidate,picked_next,selects,readIndex,integralMod,x,
      ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex]

private theorem loop_safe (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (k : Nat) (ready : ReadyCandidate n s a) (b : RegionName→Nat)
    (rank : 32768≤b "candidate_vsort_index") :
    Safety.traceSafeList (selected rest) b (loopCandidate n)
      (s.setReg "r6_lane" .nat [] (fun _=>k)) := by
  simp [loopCandidate,maskCandidate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  intro i
  exact (address_bound i.val k).trans_le rank

private theorem loop_mem (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (k : Nat) (ready : ReadyCandidate n s a) :
    (maskCandidateStep rest n s a k ready).val.mem=s.mem := rfl

#axiomsClean mask_setup_ready
#axiomsClean mask_setup_safe
#axiomsClean loop_ready
#axiomsClean loop_safe


private theorem mask_range (rest : Algebra Value32) (n : Nat) (b : RegionName→Nat)
    (hi : 32768≤b "candidate_vsort_index")
    (indices : SelectedIndex) (cur : Nat) (inside : cur≤16) (s : State Value32)
    (ready : ReadyCandidate n s (accCandidate indices n cur))
    (agree : ∀ i : Fin 32768, (s.mem "candidate_vsort_index" i.val).read .int=indices i) :
    ∃ t, range (selected rest) "r6_lane" cur 16 1 (loopCandidate n) s=some t ∧
      Safety.rangeSafe (selected rest) b "r6_lane" cur 16 1 (loopCandidate n) s ∧
      ReadyCandidate n t (accCandidate indices n 16) ∧ t.mem=s.mem := by
  by_cases h : cur<16
  · let a := accCandidate indices n cur
    let stage := maskCandidateStep rest n s a cur ready
    have next : ReadyCandidate n stage.val (accCandidate indices n (cur+1)) :=
      loop_ready rest n s indices cur ready agree
    have mem : stage.val.mem=s.mem := loop_mem rest n s a cur ready
    obtain ⟨t,ran,safe,reg,frame⟩ := mask_range rest n b hi indices (cur+1) (by omega)
      stage.val next (by rw [mem]; exact agree)
    refine ⟨t,?_,?_,reg,frame.trans mem⟩
    · rw [range.eq_1]
      simp [h,stage.property,ran]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,h,if_true,stage.property]
      exact ⟨loop_safe rest n s a cur ready b hi,safe⟩
  · have same : cur=16 := by omega
    subst cur
    refine ⟨s,?_,?_,ready,rfl⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by 16-cur
decreasing_by omega

def maskCandidateStore (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (ready : ReadyCandidate n s a) :
    {t : State Value32 // run (selected rest) (publishCandidate n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [publishCandidate,maskCandidate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

private theorem mask_store_safe (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (ready : ReadyCandidate n s a) (b : RegionName→Nat) (bound : n≤b "candidate_vscatter") :
    Safety.traceSafeList (selected rest) b (publishCandidate n) s := by
  simp [publishCandidate,maskCandidate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    ready.lanes,ready.accum]
  intro i
  exact i.isLt.trans_le bound

private theorem mask_store_cell (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (ready : ReadyCandidate n s a) (i : Fin n) :
    (maskCandidateStore rest n s a ready).val.mem "candidate_vscatter" i.val=Cell.mk .bool (a (i,PUnit.unit)) := by
  simp only [maskCandidateStore]
  exact dense_at n "candidate_vscatter" _ _ i.val i.isLt

private theorem mask_store_frame (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .bool [n]) (ready : ReadyCandidate n s a) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vscatter" ∨ n ≤ i) :
    (maskCandidateStore rest n s a ready).val.mem r i=s.mem r i := by
  simp only [maskCandidateStore]
  exact dense_frame n "candidate_vscatter" _ _ r i outside

attribute [local irreducible] maskCandidateSetup maskCandidateStore in
theorem scatterCandidateAt (rest : Algebra Value32) (n : Nat) (fit : n≤32768)
    (b : RegionName→Nat) (s : State Value32) (indices : SelectedIndex)
    (hi : 32768≤b "candidate_vsort_index") (written : n≤b "candidate_vscatter")
    (agree : ∀ i : Fin 32768, (s.mem "candidate_vsort_index" i.val).read .int=indices i) :
    ∃ t, Trace (selected rest) b (maskCandidate n).surfaceBody s t ∧
      (∀ i : Fin n, t.mem "candidate_vscatter" i.val=Cell.mk .bool ((accCandidate indices n 16) (i,PUnit.unit))) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vscatter" ∨ n ≤ i → t.mem r i=s.mem r i) := by
  let start := maskCandidateSetup rest n s
  have sm : start.val.mem=s.mem := mask_setup_mem rest n s
  have initial := mask_setup_ready rest n s indices
  obtain ⟨mid,ran,safe,ready,frame⟩ := mask_range rest n b hi indices 0 (by decide) start.val initial
    (by rw [sm]; exact agree)
  let t := maskCandidateStore rest n mid (accCandidate indices n 16) ready
  have pre : Trace (selected rest) b (setupCandidate n) s start.val :=
    ⟨start.property,mask_setup_safe rest n s b⟩
  have main : Trace (selected rest) b
     [.forRangeDyn "r6_lane" (.constNat 0) (.constNat 16) (.constNat 1) (loopCandidate n)] start.val mid := by
    exact Trace.rangeStmt ran safe
  have last : Trace (selected rest) b (publishCandidate n) mid t.val :=
    ⟨t.property,mask_store_safe rest n mid (accCandidate indices n 16) ready b written⟩
  refine ⟨t.val,?_,mask_store_cell rest n mid (accCandidate indices n 16) ready,?_⟩
  · rw [parts]
    exact pre.concat (main.concat last)
  · intro r i out
    exact (mask_store_frame rest n mid (accCandidate indices n 16) ready r i out).trans
      (congrFun (congrFun (frame.trans sm) r) i)

#axiomsClean scatterCandidateAt

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

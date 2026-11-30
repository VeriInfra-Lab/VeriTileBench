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

def maskOriginal (n : Nat) : ComputeKernel :=
  let vsort_index_ptr : RegionName := "vsort_index"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vscatter_ptr : RegionName := "vscatter"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.broadcast_to(tl.load($(vto_copy_ptr) + ((((r10_z / $(128)) % $(256)) * $(128)) + (r10_z % $(128))), dtype=tl.int64), [$(n)])
    for r10_lane in range($(16)) {
      r10_value = tl.where(tl.load($(vsort_index_ptr) + ((((r10_z / $(128)) % $(256)) * $(128)) + (r10_lane % $(128))), dtype=tl.int64) == tl.cast((r10_z % $(128)), tl.int64), tl.full([], $(1), dtype=tl.int64), r10_value)
    }
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vscatter_ptr) + r10_z, r10_value)
  }

theorem maskOriginal_exact : maskOriginal 32768=original10 := rfl

def setupOriginal (n : Nat) := (maskOriginal n).surfaceBody.take 2
def loopOriginal (n : Nat) :=
  match ((maskOriginal n).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

def publishOriginal (n : Nat) := (maskOriginal n).surfaceBody.drop 3

private theorem parts (n : Nat) : (maskOriginal n).surfaceBody=setupOriginal n ++
    [.forRangeDyn "r10_lane" (.constNat 0) (.constNat 16) (.constNat 1) (loopOriginal n)] ++ publishOriginal n := rfl

def accOriginal (indices : SelectedIndex) (n k : Nat) : Values Value32 .int [n] :=
  fun i=>selectionWord (picked indices i.1.val k)

structure ReadyOriginal (n : Nat) (s : State Value32) (acc : Values Value32 .int [n]) : Prop where
  lanes : s.regs .nat [n] "r10_z"=some (fun i=>i.1.val)
  accum : s.regs .int [n] "r10_value"=some acc

def maskOriginalSetup (rest : Algebra Value32) (n : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (setupOriginal n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [setupOriginal,maskOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

private theorem mask_setup_mem (rest : Algebra Value32) (n : Nat) (s : State Value32) :
    (maskOriginalSetup rest n s).val.mem=s.mem := rfl

private theorem mask_setup_ready (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (indices : SelectedIndex)
    (fit : n≤32768) (zero : ∀ j : Fin 32768, (s.mem "vto_copy" j.val).read .int=0)
    : ReadyOriginal n (maskOriginalSetup rest n s).val (accOriginal indices n 0) := by
  constructor
  · simp [maskOriginalSetup,State.setReg]
  · simp [maskOriginalSetup,State.setReg,accOriginal,picked,selectionWord,integralMod,integralFloorDiv]
    funext i
    have lim := i.1.isLt
    have addr : i.1.val/128%256*128+i.1.val%128<32768 := by omega
    exact zero ⟨_,addr⟩

private theorem mask_setup_safe (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (bounds : RegionName→Nat) (fit : n≤32768) (zeroBounds : 32768≤bounds "vto_copy") :
    Safety.traceSafeList (selected rest) bounds (setupOriginal n) s := by
  simp [setupOriginal,maskOriginal,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  intro i
  have lim := i.isLt
  have addr : i.val/128%256*128+i.val%128<32768 := by omega
  exact addr.trans_le zeroBounds


def maskOriginalStep (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (k : Nat) (ready : ReadyOriginal n s a) :
    {t : State Value32 // run (selected rest) (loopOriginal n)
      (s.setReg "r10_lane" .nat [] (fun _=>k))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal,maskOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

private theorem loop_ready (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (indices : SelectedIndex) (k : Nat) (ready : ReadyOriginal n s (accOriginal indices n k))
    (agree : ∀ i : Fin 32768, (s.mem "vsort_index" i.val).read .int=indices i) :
    ReadyOriginal n (maskOriginalStep rest n s (accOriginal indices n k) k ready).val
      (accOriginal indices n (k+1)) := by
  constructor
  · simp [maskOriginalStep,State.setReg,ready.lanes,ready.accum]
  · simp [maskOriginalStep,State.setReg,ready.lanes,ready.accum]
    funext i
    have x := agree ⟨readIndex 128 256 i.1.val k,address_bound i.1.val k⟩
    simp only [readIndex,Fin.val_mk] at x
    simp [accOriginal,selectionWord_picked,selects,readIndex,integralMod,x,
      ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex]

private theorem loop_safe (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (k : Nat) (ready : ReadyOriginal n s a) (b : RegionName→Nat)
    (rank : 32768≤b "vsort_index") :
    Safety.traceSafeList (selected rest) b (loopOriginal n)
      (s.setReg "r10_lane" .nat [] (fun _=>k)) := by
  simp [loopOriginal,maskOriginal,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  intro i
  exact (address_bound i.val k).trans_le rank

private theorem loop_mem (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (k : Nat) (ready : ReadyOriginal n s a) :
    (maskOriginalStep rest n s a k ready).val.mem=s.mem := rfl

#axiomsClean mask_setup_ready
#axiomsClean mask_setup_safe
#axiomsClean loop_ready
#axiomsClean loop_safe


private theorem mask_range (rest : Algebra Value32) (n : Nat) (b : RegionName→Nat)
    (hi : 32768≤b "vsort_index")
    (indices : SelectedIndex) (cur : Nat) (inside : cur≤16) (s : State Value32)
    (ready : ReadyOriginal n s (accOriginal indices n cur))
    (agree : ∀ i : Fin 32768, (s.mem "vsort_index" i.val).read .int=indices i) :
    ∃ t, range (selected rest) "r10_lane" cur 16 1 (loopOriginal n) s=some t ∧
      Safety.rangeSafe (selected rest) b "r10_lane" cur 16 1 (loopOriginal n) s ∧
      ReadyOriginal n t (accOriginal indices n 16) ∧ t.mem=s.mem := by
  by_cases h : cur<16
  · let a := accOriginal indices n cur
    let stage := maskOriginalStep rest n s a cur ready
    have next : ReadyOriginal n stage.val (accOriginal indices n (cur+1)) :=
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

def maskOriginalStore (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (ready : ReadyOriginal n s a) :
    {t : State Value32 // run (selected rest) (publishOriginal n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [publishOriginal,maskOriginal,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

private theorem mask_store_safe (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (ready : ReadyOriginal n s a) (b : RegionName→Nat) (bound : n≤b "vscatter") :
    Safety.traceSafeList (selected rest) b (publishOriginal n) s := by
  simp [publishOriginal,maskOriginal,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    ready.lanes,ready.accum]
  intro i
  exact i.isLt.trans_le bound

private theorem mask_store_cell (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (ready : ReadyOriginal n s a) (i : Fin n) :
    (maskOriginalStore rest n s a ready).val.mem "vscatter" i.val=Cell.mk .int (a (i,PUnit.unit)) := by
  simp only [maskOriginalStore]
  exact dense_at n "vscatter" _ _ i.val i.isLt

private theorem mask_store_frame (rest : Algebra Value32) (n : Nat) (s : State Value32)
    (a : Values Value32 .int [n]) (ready : ReadyOriginal n s a) (r : RegionName) (i : Nat)
    (outside : r ≠ "vscatter" ∨ n ≤ i) :
    (maskOriginalStore rest n s a ready).val.mem r i=s.mem r i := by
  simp only [maskOriginalStore]
  exact dense_frame n "vscatter" _ _ r i outside

attribute [local irreducible] maskOriginalSetup maskOriginalStore in
theorem scatterOriginalAt (rest : Algebra Value32) (n : Nat) (fit : n≤32768)
    (b : RegionName→Nat) (s : State Value32) (indices : SelectedIndex)
    (zero : ∀ j : Fin 32768, (s.mem "vto_copy" j.val).read .int=0)
    (hi : 32768≤b "vsort_index") (seed : 32768≤b "vto_copy") (written : n≤b "vscatter")
    (agree : ∀ i : Fin 32768, (s.mem "vsort_index" i.val).read .int=indices i) :
    ∃ t, Trace (selected rest) b (maskOriginal n).surfaceBody s t ∧
      (∀ i : Fin n, t.mem "vscatter" i.val=Cell.mk .int ((accOriginal indices n 16) (i,PUnit.unit))) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "vscatter" ∨ n ≤ i → t.mem r i=s.mem r i) := by
  let start := maskOriginalSetup rest n s
  have sm : start.val.mem=s.mem := mask_setup_mem rest n s
  have initial := mask_setup_ready rest n s indices fit zero
  obtain ⟨mid,ran,safe,ready,frame⟩ := mask_range rest n b hi indices 0 (by decide) start.val initial
    (by rw [sm]; exact agree)
  let t := maskOriginalStore rest n mid (accOriginal indices n 16) ready
  have pre : Trace (selected rest) b (setupOriginal n) s start.val :=
    ⟨start.property,mask_setup_safe rest n s b fit seed⟩
  have main : Trace (selected rest) b
     [.forRangeDyn "r10_lane" (.constNat 0) (.constNat 16) (.constNat 1) (loopOriginal n)] start.val mid := by
    exact Trace.rangeStmt ran safe
  have last : Trace (selected rest) b (publishOriginal n) mid t.val :=
    ⟨t.property,mask_store_safe rest n mid (accOriginal indices n 16) ready b written⟩
  refine ⟨t.val,?_,mask_store_cell rest n mid (accOriginal indices n 16) ready,?_⟩
  · rw [parts]
    exact pre.concat (main.concat last)
  · intro r i out
    exact (mask_store_frame rest n mid (accOriginal indices n 16) ready r i out).trans
      (congrFun (congrFun (frame.trans sm) r) i)

#axiomsClean scatterOriginalAt

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Graph
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.FullSafety

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem candidate_body_safe (rest : Algebra Carrier) (seq head : Nat) (positive : 0<seq) (hhead : head<16)
    (bounds : RegionName → Nat) (hq : 16*seq*128≤bounds "q") (hk : 8*seq*128≤bounds "k")
    (hv : 8*seq*128≤bounds "v") (ho : seq*16*128≤bounds "out")
    (initial : State Carrier) (ready : Ready rest seq 128 initial) :
    Safety.traceSafeList (model rest) bounds (body Bool.true 16 seq 128)
      (initial.setReg "head" .nat [] (fun _=>head)) := by
  have supported := dot_support rest
  unfold Generic.DotSupport at supported
  simp [body,candidateBody,candidateSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,supported,
    ready.r,ready.j,ready.h,ready.scale,TileShape.axisDim,positive,integralFloorDiv,integralMod,Nat.div_one,
    sum_supported]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,sum_supported]
  exact ⟨fun i j=>(Generic.block_bound head hhead i j).trans_le hq,
    fun i j=>(Generic.block_bound (head/2) (by omega : head/2<8) j i).trans_le hk,
    fun i j=>(Generic.block_bound (head/2) (by omega : head/2<8) i j).trans_le hv,
    fun i j=>(Generic.out_bound head hhead i j).trans_le ho⟩

theorem body_safe (rest : Algebra Carrier) (candidate : Bool) (seq head : Nat) (positive : 0<seq)
    (hhead : head<16) (bounds : RegionName → Nat) (hq : 16*seq*128≤bounds "q")
    (hk : 8*seq*128≤bounds "k") (hv : 8*seq*128≤bounds "v") (ho : seq*16*128≤bounds "out")
    (initial : State Carrier) (ready : Ready rest seq 128 initial) :
    Safety.traceSafeList (model rest) bounds (body candidate 16 seq 128)
      (initial.setReg "head" .nat [] (fun _=>head)) := by
  cases candidate
  · exact Generic.original_body_safe (model rest) (dotOracle rest) (dot_support rest)
      seq head positive hhead bounds hq hk hv ho initial ready
  · exact candidate_body_safe rest seq head positive hhead bounds hq hk hv ho initial ready

theorem loop_safe (rest : Algebra Carrier) (candidate : Bool) (seq : Nat) (positive : 0<seq)
    (bounds : RegionName → Nat) (hq : 16*seq*128≤bounds "q") (hk : 8*seq*128≤bounds "k")
    (hv : 8*seq*128≤bounds "v") (ho : seq*16*128≤bounds "out")
    (initial : State Carrier) (ready : Ready rest seq 128 initial) :
    Safety.rangeSafe (model rest) bounds "head" 0 16 1 (body candidate 16 seq 128) initial := by
  apply Safety.rangeSafe_of_invariant (model rest) bounds "head" 16 1 (body candidate 16 seq 128)
    (fun _ s=>Ready rest seq 128 s)
  · intro head h s r
    exact body_safe rest candidate seq head positive h bounds hq hk hv ho s r
  · intro head h s r t ran
    let next := runBody rest candidate 16 seq 128 head positive s r
    have same : next.val=t := Option.some.inj (next.property.symm.trans ran)
    rw [←same]
    exact body_ready rest candidate 16 seq 128 head positive s r
  · exact ready

theorem source_safe (rest : Algebra Carrier) (candidate : Bool) (seq : Nat) (positive : 0<seq)
    (bounds : RegionName → Nat) (hq : 16*seq*128≤bounds "q") (hk : 8*seq*128≤bounds "k")
    (hv : 8*seq*128≤bounds "v") (ho : seq*16*128≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (source candidate 16 seq 128).surfaceBody initial := by
  rw [source_split,Safety.traceSafeList_append]
  refine ⟨?_,?_⟩
  · simp [Generic.setupSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
      Safety.safeCompute,Safety.safeOp,Safety.safeExpr,Safety.safeAddress,Safety.safeMask,step,
      evalExpr,evalComputeOp,evalOp_unfold,State.setReg,Option.bind]
    all_goals simp [Safety.safeOp.eq_def,Safety.safeExpr,Safety.safeCompute,Safety.safeAddress,Safety.safeMask]
  · intro s ran
    let started := setup rest seq 128 initial
    have same : started.val=s := Option.some.inj (started.property.symm.trans ran)
    rw [←same,Safety.traceSafeList_cons]
    refine ⟨?_,?_⟩
    · have safe := loop_safe rest candidate seq positive bounds hq hk hv ho started.val (setup_ready rest seq 128 initial)
      simpa [Safety.stepSafe,evalOp_unfold,Safety.safeOp.eq_def] using safe
    · intro t ran
      simp [Safety.traceSafeList]

#axiomsClean candidate_body_safe
#axiomsClean loop_safe
#axiomsClean source_safe
end
end VeriTile.Triton.FP.BF16AttentionSoftmax

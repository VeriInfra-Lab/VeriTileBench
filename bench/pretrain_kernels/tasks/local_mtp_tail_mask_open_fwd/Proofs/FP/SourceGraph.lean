import bench.support.FP.MTPRollForward
import VeriTile.Meta.StatementAudit
namespace VeriTile.Bench.PretrainKernels.local_mtp_tail_mask_open_fwd.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
abbrev model {α : Type} (M : Algebra α) := FP.MTPRollForward.model M


namespace FillLoop
def candidate2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.cast(1.0, tl.bfloat16), [$(n)])
    for r2_lane in range($(5)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(5)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
    }
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vindex_fill_ptr) + r2_z, r2_value)
  }


def setup (n : Nat) := (candidate2 n).surfaceBody.take 2
def body (n : Nat) := match (candidate2 n).surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def tail (n : Nat) := (candidate2 n).surfaceBody.drop 3

theorem decomposition (n : Nat) : (candidate2 n).surfaceBody =
    setup n ++ ([.forRangeDyn "r2_lane" (.constNat 0) (.constNat 5) (.constNat 1) (body n)] ++ tail n) := by rfl

def setupExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (setup n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [setup,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind]
  rfl

def bodyExecution {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    {t : State α // run (model M) (body n)
      (initial.setReg "r2_lane" .nat [] (fun _ => lane)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [body,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,hz,hv]
  rfl

def zeroValue {α : Type} (M : Algebra α) : α := M.cast none .real .bf16 (M.literal none .real 0.0)
def oneValue {α : Type} (M : Algebra α) : α := M.cast none .real .bf16 (M.literal none .real 1.0)
def nextValues {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat)
    (initial : State α) (values : Values α .bf16 [n]) : Values α .bf16 [n] :=
  fun i => if Cell.read .int (initial.mem "candidate_vremainder" (lane%5)) = Int.ofNat (i.1.val%128)
    then zeroValue M else values i

theorem setup_z {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    (setupExecution M n initial).val.regs .nat [n] "r2_z" = some (fun i => i.1.val) := by
  simp [setupExecution,State.setReg]

theorem setup_value {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    (setupExecution M n initial).val.regs .bf16 [n] "r2_value" = some (fun _ => oneValue M) := by
  simp [setupExecution,State.setReg,oneValue,model,FP.MTPRollForward.model,ofFloat,toFloat]

theorem setup_mem {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    (setupExecution M n initial).val.mem = initial.mem := by rfl

theorem body_z {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .nat [n] "r2_z" = some (fun i => i.1.val) := by
  simp [bodyExecution,State.setReg,hz]
theorem body_value {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .bf16 [n] "r2_value" =
      some (nextValues M n lane initial values) := by
  simp [bodyExecution,State.setReg,nextValues,zeroValue,model,FP.MTPRollForward.model,
    integralMod,numeric,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,Int.natCast_emod]
  try rfl
theorem body_mem {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.mem = initial.mem := by rfl

def tailExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    {t : State α // run (model M) (tail n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tail,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hv]
  rfl

theorem tail_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) (i : Fin n) :
    (tailExecution M n initial values hz hv).val.mem "candidate_vindex_fill" i.val =
      Cell.mk .bf16 (values (i,PUnit.unit)) := by
  simp only [tailExecution]
  rw [dense_at n "candidate_vindex_fill" _ _ i.val i.isLt]
  simp only [Cell.read_same,ofFloat,toFloat,FP.MTPRollForward.cast_same]
  rfl


def expected {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (count : Nat) : Values α .bf16 [n] :=
  (List.range count).foldl (fun values lane => nextValues M n lane initial values) (fun _ => oneValue M)

theorem expected_succ {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (count : Nat) :
    expected M n initial (count+1) = nextValues M n count initial (expected M n initial count) := by
  simp [expected,List.range_succ,List.foldl_append]

structure FillState {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (count : Nat) where
  state : State α
  z : state.regs .nat [n] "r2_z" = some (fun i => i.1.val)
  value : state.regs .bf16 [n] "r2_value" = some (expected M n initial count)
  mem : state.mem = initial.mem

def setupState {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : FillState M n initial 0 // run (model M) (setup n) initial = some t.state} := by
  let t := setupExecution M n initial
  refine ⟨⟨t.val,setup_z M n initial,?_,setup_mem M n initial⟩,t.property⟩
  simpa only [expected,List.range_zero,List.foldl_nil] using setup_value M n initial

def stepState {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (count : Nat) (current : FillState M n initial count) :
    {t : FillState M n initial (count+1) // run (model M) (body n)
      (current.state.setReg "r2_lane" .nat [] (fun _ => count)) = some t.state} := by
  let t := bodyExecution M n count current.state (expected M n initial count) current.z current.value
  refine ⟨⟨t.val,body_z M n count current.state _ current.z current.value,?_,
    (body_mem M n count current.state _ current.z current.value).trans current.mem⟩,t.property⟩
  have h := body_value M n count current.state (expected M n initial count) current.z current.value
  rw [expected_succ]
  change t.val.regs .bf16 [n] "r2_value" = _
  rw [h]
  congr 1
  unfold nextValues
  rw [current.mem]

structure Trace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) where
  t0 : FillState M n initial 0
  t1 : FillState M n initial 1
  t2 : FillState M n initial 2
  t3 : FillState M n initial 3
  t4 : FillState M n initial 4
  t5 : FillState M n initial 5
  final : State α
  h0 : run (model M) (setup n) initial = some t0.state
  h1 : run (model M) (body n) (t0.state.setReg "r2_lane" .nat [] (fun _ => 0)) = some t1.state
  h2 : run (model M) (body n) (t1.state.setReg "r2_lane" .nat [] (fun _ => 1)) = some t2.state
  h3 : run (model M) (body n) (t2.state.setReg "r2_lane" .nat [] (fun _ => 2)) = some t3.state
  h4 : run (model M) (body n) (t3.state.setReg "r2_lane" .nat [] (fun _ => 3)) = some t4.state
  h5 : run (model M) (body n) (t4.state.setReg "r2_lane" .nat [] (fun _ => 4)) = some t5.state
  ht : run (model M) (tail n) t5.state = some final

def trace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : Trace M n initial := by
  obtain ⟨t0,h0⟩ := setupState M n initial
  obtain ⟨t1,h1⟩ := stepState M n initial 0 t0
  obtain ⟨t2,h2⟩ := stepState M n initial 1 t1
  obtain ⟨t3,h3⟩ := stepState M n initial 2 t2
  obtain ⟨t4,h4⟩ := stepState M n initial 3 t3
  obtain ⟨t5,h5⟩ := stepState M n initial 4 t4
  obtain ⟨final,ht⟩ := tailExecution M n t5.state (expected M n initial 5) t5.z t5.value
  exact ⟨t0,t1,t2,t3,t4,t5,final,h0,h1,h2,h3,h4,h5,ht⟩

theorem trace_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (t : Trace M n initial) :
    run (model M) (candidate2 n).surfaceBody initial = some t.final := by
  rw [decomposition,run_append,t.h0]
  simp only [Option.bind_some,List.cons_append,List.nil_append,run,step,evalOp_unfold]
  change ((range (model M) "r2_lane" 0 5 1 (body n) t.t0.state) >>= fun z => run (model M) (tail n) z) = some t.final
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h1]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h2]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h3]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h4]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h5]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,Option.bind_some]
  exact t.ht


theorem tail_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    (tailExecution M n initial values hz hv).val.mem q offset = initial.mem q offset := by
  simp only [tailExecution]
  exact dense_frame n "candidate_vindex_fill" _ _ q offset outside

theorem trace_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : Trace M n initial) (i : Fin n) :
    t.final.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (expected M n initial 5 (i,PUnit.unit)) := by
  have eq : t.final = (tailExecution M n t.t5.state (expected M n initial 5) t.t5.z t.t5.value).val :=
    Option.some.inj (t.ht.symm.trans (tailExecution M n t.t5.state (expected M n initial 5) t.t5.z t.t5.value).property)
  rw [eq]
  exact tail_at M n t.t5.state (expected M n initial 5) t.t5.z t.t5.value i

theorem trace_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : Trace M n initial) (q : RegionName) (offset : Nat)
    (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    t.final.mem q offset = initial.mem q offset := by
  have eq : t.final = (tailExecution M n t.t5.state (expected M n initial 5) t.t5.z t.t5.value).val :=
    Option.some.inj (t.ht.symm.trans (tailExecution M n t.t5.state (expected M n initial 5) t.t5.z t.t5.value).property)
  rw [eq,tail_frame M n t.t5.state (expected M n initial 5) t.t5.z t.t5.value q offset outside]
  exact congrFun (congrFun t.t5.mem q) offset

def execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate2 n).surfaceBody initial = some t} :=
  ⟨(trace M n initial).final,trace_run M n initial (trace M n initial)⟩

theorem execution_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (execution M n initial).val.mem "candidate_vindex_fill" i.val =
      Cell.mk .bf16 (expected M n initial 5 (i,PUnit.unit)) :=
  trace_at M n initial (trace M n initial) i

theorem execution_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset :=
  trace_frame M n initial (trace M n initial) q offset outside


theorem setup_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounds : RegionName → Nat) (initial : State α) :
    Safety.traceSafeList (model M) bounds (setup n) initial := by
  simp [setup,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  try simp only [Safety.safeOp.eq_def]

theorem body_safe {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat)
    (bounds : RegionName → Nat) (hr : 5≤bounds "candidate_vremainder")
    (initial : State α) (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    Safety.traceSafeList (model M) bounds (body n) (initial.setReg "r2_lane" .nat [] (fun _ => lane)) := by
  simp [body,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hv]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hr)

theorem tail_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounds : RegionName → Nat) (hw : n≤bounds "candidate_vindex_fill")
    (initial : State α) (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    Safety.traceSafeList (model M) bounds (tail n) initial := by
  simp [tail,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hv]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals first | exact True.intro | (intro i; exact Nat.lt_of_lt_of_le i.isLt hw)

theorem loop_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (t : Trace M n initial) :
    range (model M) "r2_lane" 0 5 1 (body n) t.t0.state = some t.t5.state := by
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h1,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h2,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h3,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h4,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h5,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp

theorem trace_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounds : RegionName → Nat) (hr : 5≤bounds "candidate_vremainder")
    (hw : n≤bounds "candidate_vindex_fill") (initial : State α) (t : Trace M n initial) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  rw [decomposition,Safety.traceSafeList_append]
  refine ⟨setup_safe M n bounds initial,?_⟩
  intro z hz
  have ez : z=t.t0.state := Option.some.inj (hz.symm.trans t.h0)
  subst z
  have safeRange : Safety.rangeSafe (model M) bounds "r2_lane" 0 5 1 (body n) t.t0.state := by
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 0 bounds hr t.t0.state (expected M n initial 0) t.t0.z t.t0.value,?_⟩
    rw [t.h1]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 1 bounds hr t.t1.state (expected M n initial 1) t.t1.z t.t1.value,?_⟩
    rw [t.h2]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 2 bounds hr t.t2.state (expected M n initial 2) t.t2.z t.t2.value,?_⟩
    rw [t.h3]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 3 bounds hr t.t3.state (expected M n initial 3) t.t3.z t.t3.value,?_⟩
    rw [t.h4]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 4 bounds hr t.t4.state (expected M n initial 4) t.t4.z t.t4.value,?_⟩
    rw [t.h5]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp
  simp only [List.cons_append,List.nil_append]
  apply Safety.traceSafeList_cons_intro
  · simpa [Safety.stepSafe,Safety.safeOp,evalOp_unfold] using safeRange
  · intro out executed
    simp only [step,evalOp_unfold,Option.bind_eq_bind,Option.bind_some] at executed
    change range (model M) "r2_lane" 0 5 1 (body n) t.t0.state = some out at executed
    have eq : out=t.t5.state := Option.some.inj (executed.symm.trans (loop_run M n initial t))
    subst out
    exact tail_safe M n bounds hw t.t5.state (expected M n initial 5) t.t5.z t.t5.value

#axiomsClean trace_safe
end FillLoop

def originalSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(2))
    r0_value = tl.cast(0.0, tl.bfloat16)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(2)])
    tl.store($(vfill_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(n))
    r1_value = tl.where(((r1_z % $(128)) == $(15)), tl.load($(vfill_ptr) + ((r1_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.cast(1.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vselect_scatter_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(2))
    r2_value = tl.cast(0.0, tl.bfloat16)
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(2)])
    tl.store($(vfill_1_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(n))
    r3_value = tl.where(((r3_z % $(128)) == $(47)), tl.load($(vfill_1_ptr) + ((r3_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(vselect_scatter_ptr) + ((((r3_z / $(128)) % $(2)) * $(128)) + (r3_z % $(128))), dtype=tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vselect_scatter_1_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(2))
    r4_value = tl.cast(0.0, tl.bfloat16)
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(2)])
    tl.store($(vfill_2_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(n))
    r5_value = tl.where(((r5_z % $(128)) == $(79)), tl.load($(vfill_2_ptr) + ((r5_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(vselect_scatter_1_ptr) + ((((r5_z / $(128)) % $(2)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vselect_scatter_2_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(input0_ptr) + ((((r6_z / $(128)) % $(2)) * $(128)) + (r6_z % $(128))), dtype=tl.bfloat16) * tl.load($(vselect_scatter_2_ptr) + ((((r6_z / $(128)) % $(2)) * $(128)) + (r6_z % $(128))), dtype=tl.bfloat16))
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vmul_ptr) + r6_z, r6_value)
    z = tl.arange($(n))
    value = tl.load($(vmul_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(2))
    r0_value = tl.cast(0.0, tl.bfloat16)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(2)])
    tl.store($(vfill_ptr) + r0_z, r0_value)
  }

def original0Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original0 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original0,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original0Execution

def original1 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.where(((r1_z % $(128)) == $(15)), tl.load($(vfill_ptr) + ((r1_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.cast(1.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vselect_scatter_ptr) + r1_z, r1_value)
  }

def original1Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original1 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original1,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original1Execution

def original2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r2_z = tl.arange($(2))
    r2_value = tl.cast(0.0, tl.bfloat16)
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(2)])
    tl.store($(vfill_1_ptr) + r2_z, r2_value)
  }

def original2Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original2 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original2,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where(((r3_z % $(128)) == $(47)), tl.load($(vfill_1_ptr) + ((r3_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(vselect_scatter_ptr) + ((((r3_z / $(128)) % $(2)) * $(128)) + (r3_z % $(128))), dtype=tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vselect_scatter_1_ptr) + r3_z, r3_value)
  }

def original3Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original3 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original3,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original3Execution

def original4 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r4_z = tl.arange($(2))
    r4_value = tl.cast(0.0, tl.bfloat16)
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(2)])
    tl.store($(vfill_2_ptr) + r4_z, r4_value)
  }

def original4Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original4 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original4,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original4Execution

def original5 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where(((r5_z % $(128)) == $(79)), tl.load($(vfill_2_ptr) + ((r5_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(vselect_scatter_1_ptr) + ((((r5_z / $(128)) % $(2)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vselect_scatter_2_ptr) + r5_z, r5_value)
  }

def original5Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original5 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original5,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original5Execution

def original6 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(input0_ptr) + ((((r6_z / $(128)) % $(2)) * $(128)) + (r6_z % $(128))), dtype=tl.bfloat16) * tl.load($(vselect_scatter_2_ptr) + ((((r6_z / $(128)) % $(2)) * $(128)) + (r6_z % $(128))), dtype=tl.bfloat16))
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vmul_ptr) + r6_z, r6_value)
  }

def original6Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original6 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original6,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original6Execution

def original7 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vfill_1_ptr : RegionName := "vfill_1"
  let vselect_scatter_1_ptr : RegionName := "vselect_scatter_1"
  let vfill_2_ptr : RegionName := "vfill_2"
  let vselect_scatter_2_ptr : RegionName := "vselect_scatter_2"
  let vmul_ptr : RegionName := "vmul"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vmul_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original7Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (original7 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [original7,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original7Execution

theorem original_stages (n : Nat) : (originalSource n).surfaceBody =
    (original0 n).surfaceBody ++ ((original1 n).surfaceBody ++ ((original2 n).surfaceBody ++ ((original3 n).surfaceBody ++ ((original4 n).surfaceBody ++ ((original5 n).surfaceBody ++ ((original6 n).surfaceBody ++ ((original7 n).surfaceBody))))))) := by rfl

def candidateSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(5))
    r0_value = (tl.load($(constantcb21bbcb16_ptr) + (r0_z + $(1)), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(5)])
    tl.store($(candidate_vsub_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(5))
    r1_value = (tl.load($(candidate_vsub_ptr) + r1_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(5)])
    tl.store($(candidate_vremainder_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.cast(1.0, tl.bfloat16), [$(n)])
    for r2_lane in range($(5)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(5)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
    }
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vindex_fill_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(2))
    r3_value = tl.cast(1.0, tl.bfloat16)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(2)])
    tl.store($(candidate_vfill_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(n))
    r4_value = tl.where(((r4_z % $(128)) == $(127)), tl.load($(candidate_vfill_ptr) + ((r4_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(candidate_vindex_fill_ptr) + ((((r4_z / $(128)) % $(2)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vselect_scatter_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(n))
    r5_value = (tl.load($(input0_ptr) + ((((r5_z / $(128)) % $(2)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vselect_scatter_ptr) + ((((r5_z / $(128)) % $(2)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r5_z, r5_value)
    z = tl.arange($(n))
    value = tl.load($(candidate_vmul_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(5))
    r0_value = (tl.load($(constantcb21bbcb16_ptr) + (r0_z + $(1)), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(5)])
    tl.store($(candidate_vsub_ptr) + r0_z, r0_value)
  }

def candidate0Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate0 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [candidate0,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate0Execution

def candidate1 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r1_z = tl.arange($(5))
    r1_value = (tl.load($(candidate_vsub_ptr) + r1_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(5)])
    tl.store($(candidate_vremainder_ptr) + r1_z, r1_value)
  }

def candidate1Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate1 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [candidate1,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate1Execution

def candidate2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.cast(1.0, tl.bfloat16), [$(n)])
    for r2_lane in range($(5)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(5)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
    }
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vindex_fill_ptr) + r2_z, r2_value)
  }


def candidate2Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate2 n).surfaceBody initial = some t} :=
  FillLoop.execution M n initial
#axiomsClean candidate2Execution

def candidate3 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r3_z = tl.arange($(2))
    r3_value = tl.cast(1.0, tl.bfloat16)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(2)])
    tl.store($(candidate_vfill_ptr) + r3_z, r3_value)
  }

def candidate3Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate3 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [candidate3,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate3Execution

def candidate4 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.where(((r4_z % $(128)) == $(127)), tl.load($(candidate_vfill_ptr) + ((r4_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(candidate_vindex_fill_ptr) + ((((r4_z / $(128)) % $(2)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vselect_scatter_ptr) + r4_z, r4_value)
  }

def candidate4Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate4 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [candidate4,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate4Execution

def candidate5 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r5_z = tl.arange($(n))
    r5_value = (tl.load($(input0_ptr) + ((((r5_z / $(128)) % $(2)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vselect_scatter_ptr) + ((((r5_z / $(128)) % $(2)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r5_z, r5_value)
  }

def candidate5Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate5 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [candidate5,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate5Execution

def candidate6 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constantcb21bbcb16_ptr : RegionName := "constantcb21bbcb16"
  let out_ptr : RegionName := "out"
  let vfill_ptr : RegionName := "vfill"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vmul_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate6Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate6 n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp (maxSteps := 800000) [candidate6,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate6Execution

theorem candidate_stages (n : Nat) : (candidateSource n).surfaceBody =
    (candidate0 n).surfaceBody ++ ((candidate1 n).surfaceBody ++ ((candidate2 n).surfaceBody ++ ((candidate3 n).surfaceBody ++ ((candidate4 n).surfaceBody ++ ((candidate5 n).surfaceBody ++ ((candidate6 n).surfaceBody)))))) := by rfl

def zeroValue {α : Type} (M : Algebra α) : α := M.cast none .real .bf16 (M.literal none .real 0.0)
def oneValue {α : Type} (M : Algebra α) : α := M.cast none .real .bf16 (M.literal none .real 1.0)
def ordinaryIndex (z : Nat) : Nat := z/128%2*128+z%128
def truncRem (a : Int) : Int := a - if a<0 then -(128*((-a)/128)) else 128*(a/128)

theorem original0_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 2) :
    (original0Execution M n initial).val.mem "vfill" i.val = Cell.mk .bf16 (zeroValue M) := by
  simp only [original0Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at 2 "vfill" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original0_at

theorem original1_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original1Execution M n initial).val.mem "vselect_scatter" i.val = Cell.mk .bf16 (if i.val%128=15 then Cell.read .bf16 (initial.mem "vfill" (i.val/128%2)) else oneValue M) := by
  simp only [original1Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "vselect_scatter" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original1_at

theorem original2_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 2) :
    (original2Execution M n initial).val.mem "vfill_1" i.val = Cell.mk .bf16 (zeroValue M) := by
  simp only [original2Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at 2 "vfill_1" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original2_at

theorem original3_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original3Execution M n initial).val.mem "vselect_scatter_1" i.val = Cell.mk .bf16 (if i.val%128=47 then Cell.read .bf16 (initial.mem "vfill_1" (i.val/128%2)) else Cell.read .bf16 (initial.mem "vselect_scatter" (ordinaryIndex i.val))) := by
  simp only [original3Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "vselect_scatter_1" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original3_at

theorem original4_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 2) :
    (original4Execution M n initial).val.mem "vfill_2" i.val = Cell.mk .bf16 (zeroValue M) := by
  simp only [original4Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at 2 "vfill_2" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original4_at

theorem original5_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original5Execution M n initial).val.mem "vselect_scatter_2" i.val = Cell.mk .bf16 (if i.val%128=79 then Cell.read .bf16 (initial.mem "vfill_2" (i.val/128%2)) else Cell.read .bf16 (initial.mem "vselect_scatter_1" (ordinaryIndex i.val))) := by
  simp only [original5Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "vselect_scatter_2" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original5_at

theorem original6_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original6Execution M n initial).val.mem "vmul" i.val = Cell.mk .bf16 (M.binary none .bf16 .mul (Cell.read .bf16 (initial.mem "input0" (ordinaryIndex i.val))) (Cell.read .bf16 (initial.mem "vselect_scatter_2" (ordinaryIndex i.val)))) := by
  simp only [original6Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "vmul" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original6_at

theorem original7_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original7Execution M n initial).val.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "vmul" (ordinaryIndex i.val))) := by
  simp only [original7Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "out" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original7_at

theorem candidate0_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 5) :
    (candidate0Execution M n initial).val.mem "candidate_vsub" i.val = Cell.mk .int (Cell.read .int (initial.mem "constantcb21bbcb16" (i.val+1))-1) := by
  simp only [candidate0Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at 5 "candidate_vsub" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate0_at

theorem candidate1_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 5) :
    (candidate1Execution M n initial).val.mem "candidate_vremainder" i.val = Cell.mk .int (truncRem (Cell.read .int (initial.mem "candidate_vsub" i.val))) := by
  simp only [candidate1Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at 5 "candidate_vremainder" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate1_at

theorem candidate2_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (candidate2Execution M n initial).val.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (if Cell.read .int (initial.mem "candidate_vremainder" 4)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 3)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 2)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 1)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 0)=Int.ofNat (i.val%128) then zeroValue M else (oneValue M)))))) := by
  simp only [candidate2Execution]
  rw [FillLoop.execution_at]
  simp [FillLoop.expected,List.range_succ,List.foldl_append,
    FillLoop.nextValues,FillLoop.oneValue,FillLoop.zeroValue,zeroValue,oneValue]
#axiomsClean candidate2_at

theorem candidate3_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 2) :
    (candidate3Execution M n initial).val.mem "candidate_vfill" i.val = Cell.mk .bf16 (oneValue M) := by
  simp only [candidate3Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at 2 "candidate_vfill" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate3_at

theorem candidate4_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (candidate4Execution M n initial).val.mem "candidate_vselect_scatter" i.val = Cell.mk .bf16 (if i.val%128=127 then Cell.read .bf16 (initial.mem "candidate_vfill" (i.val/128%2)) else Cell.read .bf16 (initial.mem "candidate_vindex_fill" (ordinaryIndex i.val))) := by
  simp only [candidate4Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "candidate_vselect_scatter" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate4_at

theorem candidate5_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (candidate5Execution M n initial).val.mem "candidate_vmul" i.val = Cell.mk .bf16 (M.binary none .bf16 .mul (Cell.read .bf16 (initial.mem "input0" (ordinaryIndex i.val))) (Cell.read .bf16 (initial.mem "candidate_vselect_scatter" (ordinaryIndex i.val)))) := by
  simp only [candidate5Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "candidate_vmul" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate5_at

theorem candidate6_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (candidate6Execution M n initial).val.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vmul" (ordinaryIndex i.val))) := by
  simp only [candidate6Execution]
  try rw [singleton_scatter_zero]
  rw [dense_at n "out" _ _ i.val i.isLt]
  try simp [zeroValue,oneValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate6_at

theorem original0_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vfill" ∨ 2≤offset) :
    (original0Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original0Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 2 "vfill" _ _ q offset outside

theorem original0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vfill" ∨ 2≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original0Execution M n initial).val := Option.some.inj (executed.symm.trans (original0Execution M n initial).property)
  rw [eq]
  exact original0_frame M n initial q offset outside

theorem original0_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original0 n).surfaceBody initial = some final) (i : Fin 2) :
    final.mem "vfill" i.val = Cell.mk .bf16 (zeroValue M) := by
  have eq : final = (original0Execution M n initial).val := Option.some.inj (executed.symm.trans (original0Execution M n initial).property)
  rw [eq]
  exact original0_at M n initial i

theorem original1_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_scatter" ∨ n≤offset) :
    (original1Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original1Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "vselect_scatter" _ _ q offset outside

theorem original1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_scatter" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original1Execution M n initial).val := Option.some.inj (executed.symm.trans (original1Execution M n initial).property)
  rw [eq]
  exact original1_frame M n initial q offset outside

theorem original1_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original1 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vselect_scatter" i.val = Cell.mk .bf16 (if i.val%128=15 then Cell.read .bf16 (initial.mem "vfill" (i.val/128%2)) else oneValue M) := by
  have eq : final = (original1Execution M n initial).val := Option.some.inj (executed.symm.trans (original1Execution M n initial).property)
  rw [eq]
  exact original1_at M n initial i

theorem original2_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vfill_1" ∨ 2≤offset) :
    (original2Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original2Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 2 "vfill_1" _ _ q offset outside

theorem original2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vfill_1" ∨ 2≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original2Execution M n initial).val := Option.some.inj (executed.symm.trans (original2Execution M n initial).property)
  rw [eq]
  exact original2_frame M n initial q offset outside

theorem original2_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original2 n).surfaceBody initial = some final) (i : Fin 2) :
    final.mem "vfill_1" i.val = Cell.mk .bf16 (zeroValue M) := by
  have eq : final = (original2Execution M n initial).val := Option.some.inj (executed.symm.trans (original2Execution M n initial).property)
  rw [eq]
  exact original2_at M n initial i

theorem original3_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_scatter_1" ∨ n≤offset) :
    (original3Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original3Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "vselect_scatter_1" _ _ q offset outside

theorem original3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_scatter_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original3Execution M n initial).val := Option.some.inj (executed.symm.trans (original3Execution M n initial).property)
  rw [eq]
  exact original3_frame M n initial q offset outside

theorem original3_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vselect_scatter_1" i.val = Cell.mk .bf16 (if i.val%128=47 then Cell.read .bf16 (initial.mem "vfill_1" (i.val/128%2)) else Cell.read .bf16 (initial.mem "vselect_scatter" (ordinaryIndex i.val))) := by
  have eq : final = (original3Execution M n initial).val := Option.some.inj (executed.symm.trans (original3Execution M n initial).property)
  rw [eq]
  exact original3_at M n initial i

theorem original4_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vfill_2" ∨ 2≤offset) :
    (original4Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original4Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 2 "vfill_2" _ _ q offset outside

theorem original4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vfill_2" ∨ 2≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original4Execution M n initial).val := Option.some.inj (executed.symm.trans (original4Execution M n initial).property)
  rw [eq]
  exact original4_frame M n initial q offset outside

theorem original4_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original4 n).surfaceBody initial = some final) (i : Fin 2) :
    final.mem "vfill_2" i.val = Cell.mk .bf16 (zeroValue M) := by
  have eq : final = (original4Execution M n initial).val := Option.some.inj (executed.symm.trans (original4Execution M n initial).property)
  rw [eq]
  exact original4_at M n initial i

theorem original5_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_scatter_2" ∨ n≤offset) :
    (original5Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original5Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "vselect_scatter_2" _ _ q offset outside

theorem original5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_scatter_2" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original5Execution M n initial).val := Option.some.inj (executed.symm.trans (original5Execution M n initial).property)
  rw [eq]
  exact original5_frame M n initial q offset outside

theorem original5_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vselect_scatter_2" i.val = Cell.mk .bf16 (if i.val%128=79 then Cell.read .bf16 (initial.mem "vfill_2" (i.val/128%2)) else Cell.read .bf16 (initial.mem "vselect_scatter_1" (ordinaryIndex i.val))) := by
  have eq : final = (original5Execution M n initial).val := Option.some.inj (executed.symm.trans (original5Execution M n initial).property)
  rw [eq]
  exact original5_at M n initial i

theorem original6_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vmul" ∨ n≤offset) :
    (original6Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original6Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "vmul" _ _ q offset outside

theorem original6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original6 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original6Execution M n initial).val := Option.some.inj (executed.symm.trans (original6Execution M n initial).property)
  rw [eq]
  exact original6_frame M n initial q offset outside

theorem original6_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original6 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vmul" i.val = Cell.mk .bf16 (M.binary none .bf16 .mul (Cell.read .bf16 (initial.mem "input0" (ordinaryIndex i.val))) (Cell.read .bf16 (initial.mem "vselect_scatter_2" (ordinaryIndex i.val)))) := by
  have eq : final = (original6Execution M n initial).val := Option.some.inj (executed.symm.trans (original6Execution M n initial).property)
  rw [eq]
  exact original6_at M n initial i

theorem original7_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    (original7Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original7Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "out" _ _ q offset outside

theorem original7_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original7 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original7Execution M n initial).val := Option.some.inj (executed.symm.trans (original7Execution M n initial).property)
  rw [eq]
  exact original7_frame M n initial q offset outside

theorem original7_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original7 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "vmul" (ordinaryIndex i.val))) := by
  have eq : final = (original7Execution M n initial).val := Option.some.inj (executed.symm.trans (original7Execution M n initial).property)
  rw [eq]
  exact original7_at M n initial i

structure OriginalTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  s6 : State α
  s7 : State α
  h0 : run (model M) (original0 n).surfaceBody initial = some s0
  h1 : run (model M) (original1 n).surfaceBody s0 = some s1
  h2 : run (model M) (original2 n).surfaceBody s1 = some s2
  h3 : run (model M) (original3 n).surfaceBody s2 = some s3
  h4 : run (model M) (original4 n).surfaceBody s3 = some s4
  h5 : run (model M) (original5 n).surfaceBody s4 = some s5
  h6 : run (model M) (original6 n).surfaceBody s5 = some s6
  h7 : run (model M) (original7 n).surfaceBody s6 = some s7

def originalTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : OriginalTrace M n initial := by
  obtain ⟨s0,h0⟩ := original0Execution M n initial
  obtain ⟨s1,h1⟩ := original1Execution M n s0
  obtain ⟨s2,h2⟩ := original2Execution M n s1
  obtain ⟨s3,h3⟩ := original3Execution M n s2
  obtain ⟨s4,h4⟩ := original4Execution M n s3
  obtain ⟨s5,h5⟩ := original5Execution M n s4
  obtain ⟨s6,h6⟩ := original6Execution M n s5
  obtain ⟨s7,h7⟩ := original7Execution M n s6
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem original_trace_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : OriginalTrace M n initial) : run (model M) (originalSource n).surfaceBody initial = some t.s7 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  exact t.h7

#axiomsClean original_trace_run

theorem candidate0_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub" ∨ 5≤offset) :
    (candidate0Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate0Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 5 "candidate_vsub" _ _ q offset outside

theorem candidate0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub" ∨ 5≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate0Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M n initial).property)
  rw [eq]
  exact candidate0_frame M n initial q offset outside

theorem candidate0_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate0 n).surfaceBody initial = some final) (i : Fin 5) :
    final.mem "candidate_vsub" i.val = Cell.mk .int (Cell.read .int (initial.mem "constantcb21bbcb16" (i.val+1))-1) := by
  have eq : final = (candidate0Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M n initial).property)
  rw [eq]
  exact candidate0_at M n initial i

theorem candidate1_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ 5≤offset) :
    (candidate1Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate1Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 5 "candidate_vremainder" _ _ q offset outside

theorem candidate1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ 5≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate1Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate1Execution M n initial).property)
  rw [eq]
  exact candidate1_frame M n initial q offset outside

theorem candidate1_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate1 n).surfaceBody initial = some final) (i : Fin 5) :
    final.mem "candidate_vremainder" i.val = Cell.mk .int (truncRem (Cell.read .int (initial.mem "candidate_vsub" i.val))) := by
  have eq : final = (candidate1Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate1Execution M n initial).property)
  rw [eq]
  exact candidate1_at M n initial i

theorem candidate2_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    (candidate2Execution M n initial).val.mem q offset = initial.mem q offset := by
  exact FillLoop.execution_frame M n initial q offset outside

theorem candidate2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate2Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate2Execution M n initial).property)
  rw [eq]
  exact candidate2_frame M n initial q offset outside

theorem candidate2_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate2 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (if Cell.read .int (initial.mem "candidate_vremainder" 4)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 3)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 2)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 1)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 0)=Int.ofNat (i.val%128) then zeroValue M else (oneValue M)))))) := by
  have eq : final = (candidate2Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate2Execution M n initial).property)
  rw [eq]
  exact candidate2_at M n initial i

theorem candidate3_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vfill" ∨ 2≤offset) :
    (candidate3Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate3Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 2 "candidate_vfill" _ _ q offset outside

theorem candidate3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vfill" ∨ 2≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate3Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M n initial).property)
  rw [eq]
  exact candidate3_frame M n initial q offset outside

theorem candidate3_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate3 n).surfaceBody initial = some final) (i : Fin 2) :
    final.mem "candidate_vfill" i.val = Cell.mk .bf16 (oneValue M) := by
  have eq : final = (candidate3Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M n initial).property)
  rw [eq]
  exact candidate3_at M n initial i

theorem candidate4_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vselect_scatter" ∨ n≤offset) :
    (candidate4Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate4Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "candidate_vselect_scatter" _ _ q offset outside

theorem candidate4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vselect_scatter" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate4Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate4Execution M n initial).property)
  rw [eq]
  exact candidate4_frame M n initial q offset outside

theorem candidate4_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate4 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vselect_scatter" i.val = Cell.mk .bf16 (if i.val%128=127 then Cell.read .bf16 (initial.mem "candidate_vfill" (i.val/128%2)) else Cell.read .bf16 (initial.mem "candidate_vindex_fill" (ordinaryIndex i.val))) := by
  have eq : final = (candidate4Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate4Execution M n initial).property)
  rw [eq]
  exact candidate4_at M n initial i

theorem candidate5_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmul" ∨ n≤offset) :
    (candidate5Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate5Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "candidate_vmul" _ _ q offset outside

theorem candidate5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate5Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate5Execution M n initial).property)
  rw [eq]
  exact candidate5_frame M n initial q offset outside

theorem candidate5_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vmul" i.val = Cell.mk .bf16 (M.binary none .bf16 .mul (Cell.read .bf16 (initial.mem "input0" (ordinaryIndex i.val))) (Cell.read .bf16 (initial.mem "candidate_vselect_scatter" (ordinaryIndex i.val)))) := by
  have eq : final = (candidate5Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate5Execution M n initial).property)
  rw [eq]
  exact candidate5_at M n initial i

theorem candidate6_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    (candidate6Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate6Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "out" _ _ q offset outside

theorem candidate6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate6 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate6Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate6Execution M n initial).property)
  rw [eq]
  exact candidate6_frame M n initial q offset outside

theorem candidate6_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate6 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vmul" (ordinaryIndex i.val))) := by
  have eq : final = (candidate6Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate6Execution M n initial).property)
  rw [eq]
  exact candidate6_at M n initial i

structure CandidateTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  s6 : State α
  h0 : run (model M) (candidate0 n).surfaceBody initial = some s0
  h1 : run (model M) (candidate1 n).surfaceBody s0 = some s1
  h2 : run (model M) (candidate2 n).surfaceBody s1 = some s2
  h3 : run (model M) (candidate3 n).surfaceBody s2 = some s3
  h4 : run (model M) (candidate4 n).surfaceBody s3 = some s4
  h5 : run (model M) (candidate5 n).surfaceBody s4 = some s5
  h6 : run (model M) (candidate6 n).surfaceBody s5 = some s6

def candidateTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : CandidateTrace M n initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution M n initial
  obtain ⟨s1,h1⟩ := candidate1Execution M n s0
  obtain ⟨s2,h2⟩ := candidate2Execution M n s1
  obtain ⟨s3,h3⟩ := candidate3Execution M n s2
  obtain ⟨s4,h4⟩ := candidate4Execution M n s3
  obtain ⟨s5,h5⟩ := candidate5Execution M n s4
  obtain ⟨s6,h6⟩ := candidate6Execution M n s5
  exact ⟨s0,s1,s2,s3,s4,s5,s6,h0,h1,h2,h3,h4,h5,h6⟩

theorem candidate_trace_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : CandidateTrace M n initial) : run (model M) (candidateSource n).surfaceBody initial = some t.s6 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  exact t.h6

#axiomsClean candidate_trace_run

theorem normalized (n : Nat) (bounded : n≤256) (i : Fin n) : ordinaryIndex i.val = i.val := by
  have hi := i.isLt
  simp only [ordinaryIndex]
  try omega
def old0 {α : Type} (M : Algebra α) (_col : Nat) := oneValue M
def old1 {α : Type} (M : Algebra α) (col : Nat) := if col=15 then zeroValue M else old0 M col
def old2 {α : Type} (M : Algebra α) (col : Nat) := if col=47 then zeroValue M else old1 M col
def old3 {α : Type} (M : Algebra α) (col : Nat) := if col=79 then zeroValue M else old2 M col
def new0 {α : Type} (M : Algebra α) (_col : Nat) := oneValue M
def new1 {α : Type} (M : Algebra α) (col : Nat) := if col=15 then zeroValue M else new0 M col
def new2 {α : Type} (M : Algebra α) (col : Nat) := if col=47 then zeroValue M else new1 M col
def new3 {α : Type} (M : Algebra α) (col : Nat) := if col=79 then zeroValue M else new2 M col
def new4 {α : Type} (M : Algebra α) (col : Nat) := if col=127 then zeroValue M else new3 M col
def new5 {α : Type} (M : Algebra α) (col : Nat) := if col=127 then zeroValue M else new4 M col

theorem overlay_same {α : Type} (M : Algebra α) (col : Nat) :
    (if col=127 then oneValue M else new5 M col) = old3 M col := by
  by_cases last : col=127
  · subst col; simp [old0,old1,old2,old3,new0,new1,new2,new3,new4,new5]
  · simp [old0,old1,old2,old3,new0,new1,new2,new3,new4,new5,last]

theorem same_output {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (initial : State α)
    (constants : ∀ j : Fin 6, Cell.read .int (initial.mem "constantcb21bbcb16" j.val) =
      ([0, 16, 48, 80, 128, 128] : List Int).getD j.val 0)
    (left : OriginalTrace M n initial) (right : CandidateTrace M n initial) (i : Fin n) :
    left.s7.mem "out" i.val = right.s6.mem "out" i.val := by
  have o0 : ∀ k : Fin 2, left.s0.mem "vfill" k.val = Cell.mk .bf16 (zeroValue M) := by
    intro k
    exact original0_at_run M n initial left.s0 left.h0 k
  have o1 : ∀ k : Fin n, left.s1.mem "vselect_scatter" k.val = Cell.mk .bf16 (old1 M (k.val%128)) := by
    intro k
    rw [original1_at_run M n left.s0 left.s1 left.h1 k]
    try rw [normalized n bounded k]
    have row : k.val/128%2 < 2 := by omega
    rw [o0 ⟨k.val/128%2,row⟩]
    rfl
  have o2 : ∀ k : Fin 2, left.s2.mem "vfill_1" k.val = Cell.mk .bf16 (zeroValue M) := by
    intro k
    exact original2_at_run M n left.s1 left.s2 left.h2 k
  have o3 : ∀ k : Fin n, left.s3.mem "vselect_scatter_1" k.val = Cell.mk .bf16 (old2 M (k.val%128)) := by
    intro k
    rw [original3_at_run M n left.s2 left.s3 left.h3 k]
    try rw [normalized n bounded k]
    have row : k.val/128%2 < 2 := by omega
    rw [o2 ⟨k.val/128%2,row⟩]
    rw [original2_frame_run M n left.s1 left.s2 left.h2 "vselect_scatter" (k.val) (Or.inl (by decide))]
    rw [o1 k]
    rfl
  have o4 : ∀ k : Fin 2, left.s4.mem "vfill_2" k.val = Cell.mk .bf16 (zeroValue M) := by
    intro k
    exact original4_at_run M n left.s3 left.s4 left.h4 k
  have o5 : ∀ k : Fin n, left.s5.mem "vselect_scatter_2" k.val = Cell.mk .bf16 (old3 M (k.val%128)) := by
    intro k
    rw [original5_at_run M n left.s4 left.s5 left.h5 k]
    try rw [normalized n bounded k]
    have row : k.val/128%2 < 2 := by omega
    rw [o4 ⟨k.val/128%2,row⟩]
    rw [original4_frame_run M n left.s3 left.s4 left.h4 "vselect_scatter_1" (k.val) (Or.inl (by decide))]
    rw [o3 k]
    rfl
  have c0 : ∀ k : Fin 5, right.s0.mem "candidate_vsub" k.val = Cell.mk .int (([15, 47, 79, 127, 127] : List Int).getD k.val 0) := by
    intro k
    rw [candidate0_at_run M n initial right.s0 right.h0 k]
    have bound : k.val+1 < 6 := by have h := k.isLt; omega
    rw [constants ⟨k.val+1,bound⟩]
    try simp only [Cell.read_same]
    fin_cases k <;> norm_num [List.getD]
  have c1 : ∀ k : Fin 5, right.s1.mem "candidate_vremainder" k.val = Cell.mk .int (([15, 47, 79, 127, 127] : List Int).getD k.val 0) := by
    intro k
    rw [candidate1_at_run M n right.s0 right.s1 right.h1 k,c0 k]
    simp only [Cell.read_same]
    fin_cases k <;> norm_num [List.getD,truncRem,integralMod,integralFloorDiv]
  have c2 : ∀ k : Fin n, right.s2.mem "candidate_vindex_fill" k.val = Cell.mk .bf16 (new5 M (k.val%128)) := by
    intro k
    rw [candidate2_at_run M n right.s1 right.s2 right.h2 k]
    have r0 : right.s1.mem "candidate_vremainder" 0 = Cell.mk .int 15 := by simpa [List.getD] using c1 ⟨0,by decide⟩
    have r1 : right.s1.mem "candidate_vremainder" 1 = Cell.mk .int 47 := by simpa [List.getD] using c1 ⟨1,by decide⟩
    have r2 : right.s1.mem "candidate_vremainder" 2 = Cell.mk .int 79 := by simpa [List.getD] using c1 ⟨2,by decide⟩
    have r3 : right.s1.mem "candidate_vremainder" 3 = Cell.mk .int 127 := by simpa [List.getD] using c1 ⟨3,by decide⟩
    have r4 : right.s1.mem "candidate_vremainder" 4 = Cell.mk .int 127 := by simpa [List.getD] using c1 ⟨4,by decide⟩
    rw [r4,r3,r2,r1,r0]
    simp only [Cell.read_same]
    have h15 : (15 : Int)=Int.ofNat (k.val%128) ↔ k.val%128=15 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    have h47 : (47 : Int)=Int.ofNat (k.val%128) ↔ k.val%128=47 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    have h79 : (79 : Int)=Int.ofNat (k.val%128) ↔ k.val%128=79 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    have h127 : (127 : Int)=Int.ofNat (k.val%128) ↔ k.val%128=127 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    simp only [h15,h47,h79,h127,new0,new1,new2,new3,new4,new5]
  have c3 : ∀ k : Fin 2, right.s3.mem "candidate_vfill" k.val = Cell.mk .bf16 (oneValue M) := by
    intro k
    exact candidate3_at_run M n right.s2 right.s3 right.h3 k
  have c4 : ∀ k : Fin n, right.s4.mem "candidate_vselect_scatter" k.val = Cell.mk .bf16 (old3 M (k.val%128)) := by
    intro k
    rw [candidate4_at_run M n right.s3 right.s4 right.h4 k]
    try rw [normalized n bounded k]
    have row : k.val/128%2 < 2 := by omega
    rw [c3 ⟨k.val/128%2,row⟩]
    rw [candidate3_frame_run M n right.s2 right.s3 right.h3 "candidate_vindex_fill" (k.val) (Or.inl (by decide))]
    rw [c2 k]
    simpa only [Cell.read_same] using congrArg (Cell.mk .bf16) (overlay_same M (k.val%128))
  have leftValue : ∀ k : Fin n, left.s6.mem "vmul" k.val =
      Cell.mk .bf16 (M.binary none .bf16 .mul (Cell.read .bf16 (initial.mem "input0" k.val)) (old3 M (k.val%128))) := by
    intro k
    rw [original6_at_run M n left.s5 left.s6 left.h6 k]
    try rw [normalized n bounded k]
    rw [o5 k]
    rw [original5_frame_run M n left.s4 left.s5 left.h5 "input0" (k.val) (Or.inl (by decide))]
    rw [original4_frame_run M n left.s3 left.s4 left.h4 "input0" (k.val) (Or.inl (by decide))]
    rw [original3_frame_run M n left.s2 left.s3 left.h3 "input0" (k.val) (Or.inl (by decide))]
    rw [original2_frame_run M n left.s1 left.s2 left.h2 "input0" (k.val) (Or.inl (by decide))]
    rw [original1_frame_run M n left.s0 left.s1 left.h1 "input0" (k.val) (Or.inl (by decide))]
    rw [original0_frame_run M n initial left.s0 left.h0 "input0" (k.val) (Or.inl (by decide))]
    rfl
  have rightValue : ∀ k : Fin n, right.s5.mem "candidate_vmul" k.val =
      Cell.mk .bf16 (M.binary none .bf16 .mul (Cell.read .bf16 (initial.mem "input0" k.val)) (old3 M (k.val%128))) := by
    intro k
    rw [candidate5_at_run M n right.s4 right.s5 right.h5 k]
    try rw [normalized n bounded k]
    rw [c4 k]
    rw [candidate4_frame_run M n right.s3 right.s4 right.h4 "input0" (k.val) (Or.inl (by decide))]
    rw [candidate3_frame_run M n right.s2 right.s3 right.h3 "input0" (k.val) (Or.inl (by decide))]
    rw [candidate2_frame_run M n right.s1 right.s2 right.h2 "input0" (k.val) (Or.inl (by decide))]
    rw [candidate1_frame_run M n right.s0 right.s1 right.h1 "input0" (k.val) (Or.inl (by decide))]
    rw [candidate0_frame_run M n initial right.s0 right.h0 "input0" (k.val) (Or.inl (by decide))]
    rfl
  rw [original7_at_run M n left.s6 left.s7 left.h7 i,candidate6_at_run M n right.s5 right.s6 right.h6 i]
  try rw [normalized n bounded i]
  rw [leftValue i,rightValue i]

#axiomsClean overlay_same

theorem original0_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat)
    (hw : 2≤bounds "vfill") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original0 n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (intro i; first
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original1_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 2≤bounds "vfill")
    (hw : n≤bounds "vselect_scatter") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original1 n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original2_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat)
    (hw : 2≤bounds "vfill_1") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original2 n).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (intro i; first
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original3_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 2≤bounds "vfill_1") (hr1 : n≤bounds "vselect_scatter")
    (hw : n≤bounds "vselect_scatter_1") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original3 n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (exact Nat.lt_of_lt_of_le (by decide) hr1) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr1; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original4_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat)
    (hw : 2≤bounds "vfill_2") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original4 n).surfaceBody initial := by
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (intro i; first
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original5_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 2≤bounds "vfill_2") (hr1 : n≤bounds "vselect_scatter_1")
    (hw : n≤bounds "vselect_scatter_2") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original5 n).surfaceBody initial := by
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (exact Nat.lt_of_lt_of_le (by decide) hr1) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr1; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original6_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0") (hr1 : n≤bounds "vselect_scatter_2")
    (hw : n≤bounds "vmul") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original6 n).surfaceBody initial := by
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (exact Nat.lt_of_lt_of_le (by decide) hr1) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr1; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original7_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "vmul")
    (hw : n≤bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original7 n).surfaceBody initial := by
  simp [original7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate0_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 6≤bounds "constantcb21bbcb16")
    (hw : 5≤bounds "candidate_vsub") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate0 n).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate1_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 5≤bounds "candidate_vsub")
    (hw : 5≤bounds "candidate_vremainder") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate1 n).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate2_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 5≤bounds "candidate_vremainder")
    (hw : n≤bounds "candidate_vindex_fill") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  obtain ⟨t⟩ : Nonempty (FillLoop.Trace M n initial) := ⟨FillLoop.trace M n initial⟩
  exact FillLoop.trace_safe M n bounds hr0 hw initial t

theorem candidate3_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat)
    (hw : 2≤bounds "candidate_vfill") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate3 n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (intro i; first
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate4_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 2≤bounds "candidate_vfill") (hr1 : n≤bounds "candidate_vindex_fill")
    (hw : n≤bounds "candidate_vselect_scatter") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate4 n).surfaceBody initial := by
  simp [candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (exact Nat.lt_of_lt_of_le (by decide) hr1) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr1; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate5_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0") (hr1 : n≤bounds "candidate_vselect_scatter")
    (hw : n≤bounds "candidate_vmul") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate5 n).surfaceBody initial := by
  simp [candidate5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (exact Nat.lt_of_lt_of_le (by decide) hr1) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr1; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate6_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "candidate_vmul")
    (hw : n≤bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate6 n).surfaceBody initial := by
  simp [candidate6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original_trace_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (t : OriginalTrace M n initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vfill" ∨ 2≤offset)
    (h1 : q≠"vselect_scatter" ∨ n≤offset)
    (h2 : q≠"vfill_1" ∨ 2≤offset)
    (h3 : q≠"vselect_scatter_1" ∨ n≤offset)
    (h4 : q≠"vfill_2" ∨ 2≤offset)
    (h5 : q≠"vselect_scatter_2" ∨ n≤offset)
    (h6 : q≠"vmul" ∨ n≤offset)
    (h7 : q≠"out" ∨ n≤offset)
    : t.s7.mem q offset = initial.mem q offset := by
  rw [original7_frame_run M n t.s6 t.s7 t.h7 q offset h7]
  rw [original6_frame_run M n t.s5 t.s6 t.h6 q offset h6]
  rw [original5_frame_run M n t.s4 t.s5 t.h5 q offset h5]
  rw [original4_frame_run M n t.s3 t.s4 t.h4 q offset h4]
  rw [original3_frame_run M n t.s2 t.s3 t.h3 q offset h3]
  rw [original2_frame_run M n t.s1 t.s2 t.h2 q offset h2]
  rw [original1_frame_run M n t.s0 t.s1 t.h1 q offset h1]
  rw [original0_frame_run M n initial t.s0 t.h0 q offset h0]

theorem original_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (hc : 6≤bounds "constantcb21bbcb16")
    (h0 : 2≤bounds "vfill")
    (h1 : n≤bounds "vselect_scatter")
    (h2 : 2≤bounds "vfill_1")
    (h3 : n≤bounds "vselect_scatter_1")
    (h4 : 2≤bounds "vfill_2")
    (h5 : n≤bounds "vselect_scatter_2")
    (h6 : n≤bounds "vmul")
    (h7 : n≤bounds "out")
    (initial : State α) (t : OriginalTrace M n initial) :
    Safety.traceSafeList (model M) bounds (originalSource n).surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe M n bounded bounds  h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M n bounded bounds h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe M n bounded bounds  h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe M n bounded bounds h2 h1 h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe M n bounded bounds  h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨original5_safe M n bounded bounds h4 h3 h5 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  rw [Safety.traceSafeList_append]
  refine ⟨original6_safe M n bounded bounds hx h5 h6 t.s5,?_⟩
  intro z6 hz6
  have eq6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  exact original7_safe M n bounded bounds h6 h7 t.s6

theorem candidate_trace_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (t : CandidateTrace M n initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_vsub" ∨ 5≤offset)
    (h1 : q≠"candidate_vremainder" ∨ 5≤offset)
    (h2 : q≠"candidate_vindex_fill" ∨ n≤offset)
    (h3 : q≠"candidate_vfill" ∨ 2≤offset)
    (h4 : q≠"candidate_vselect_scatter" ∨ n≤offset)
    (h5 : q≠"candidate_vmul" ∨ n≤offset)
    (h6 : q≠"out" ∨ n≤offset)
    : t.s6.mem q offset = initial.mem q offset := by
  rw [candidate6_frame_run M n t.s5 t.s6 t.h6 q offset h6]
  rw [candidate5_frame_run M n t.s4 t.s5 t.h5 q offset h5]
  rw [candidate4_frame_run M n t.s3 t.s4 t.h4 q offset h4]
  rw [candidate3_frame_run M n t.s2 t.s3 t.h3 q offset h3]
  rw [candidate2_frame_run M n t.s1 t.s2 t.h2 q offset h2]
  rw [candidate1_frame_run M n t.s0 t.s1 t.h1 q offset h1]
  rw [candidate0_frame_run M n initial t.s0 t.h0 q offset h0]

theorem candidate_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (hc : 6≤bounds "constantcb21bbcb16")
    (h0 : 5≤bounds "candidate_vsub")
    (h1 : 5≤bounds "candidate_vremainder")
    (h2 : n≤bounds "candidate_vindex_fill")
    (h3 : 2≤bounds "candidate_vfill")
    (h4 : n≤bounds "candidate_vselect_scatter")
    (h5 : n≤bounds "candidate_vmul")
    (h6 : n≤bounds "out")
    (initial : State α) (t : CandidateTrace M n initial) :
    Safety.traceSafeList (model M) bounds (candidateSource n).surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe M n bounded bounds hc h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe M n bounded bounds h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe M n bounded bounds h1 h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe M n bounded bounds  h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨candidate4_safe M n bounded bounds h3 h2 h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨candidate5_safe M n bounded bounds hx h4 h5 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  exact candidate6_safe M n bounded bounds h5 h6 t.s5


def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource 256 else originalSource 256

def io (α : Type) : ProgramIO α α where
  inputs := [⟨.bf16,[256],"input0"⟩, ⟨.int,[6],"constantcb21bbcb16"⟩]
  outputs := [⟨.bf16,[256],"out"⟩]
  scratch := [⟨.bf16,[2],"vfill"⟩, ⟨.bf16,[256],"vselect_scatter"⟩, ⟨.bf16,[2],"vfill_1"⟩, ⟨.bf16,[256],"vselect_scatter_1"⟩, ⟨.bf16,[2],"vfill_2"⟩, ⟨.bf16,[256],"vselect_scatter_2"⟩, ⟨.bf16,[256],"vmul"⟩, ⟨.int,[5],"candidate_vsub"⟩, ⟨.int,[5],"candidate_vremainder"⟩, ⟨.bf16,[256],"candidate_vindex_fill"⟩, ⟨.bf16,[2],"candidate_vfill"⟩, ⟨.bf16,[256],"candidate_vselect_scatter"⟩, ⟨.bf16,[256],"candidate_vmul"⟩]
  buffers := ["input0", "constantcb21bbcb16", "out", "vfill", "vselect_scatter", "vfill_1", "vselect_scatter_1", "vfill_2", "vselect_scatter_2", "vmul", "candidate_vsub", "candidate_vremainder", "candidate_vindex_fill", "candidate_vfill", "candidate_vselect_scatter", "candidate_vmul"]
  read := fun _ _ j => TileShape.linearIndex _ j
  inputMask := fun _ _ _ => True
  write := fun _ _ j => TileShape.linearIndex _ j
  outputMask := fun _ _ _ => True
  scratchWrite := fun _ _ j => TileShape.linearIndex _ j
  scratchMask := fun _ _ _ => True
  schedule := fun _ => []
  encode := id
  observe := fun _ _ => id

def admissible {α : Type} (vals : (io α).Inputs) : Prop :=
  ∀ j : Fin 6, vals (1 : Fin 2) (j,PUnit.unit) = ([0,16,48,80,128,128] : List Int).getD j.val 0

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (io α) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model M,pids := fun _ => 0}]
  outputPrecision := [.bf16]

open scoped VeriTile.Spec
/-- Complete safe successful equivalence for the fixed integer boundaries,
retaining the source BF16 storage copies, signed remainder and mask order. -/
theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false allowed domain ≡[R] pipeline M Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals permitted bounds bounded initial inputsBound
  change (io α).InBounds bounds vals at bounded
  change (io α).InputCells vals initial at inputsBound
  have inputsRead := inputsBound.toInputBinding
  change admissible vals ∧ allowed vals at permitted
  have h_input0 : 256≤bounds "input0" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "input0" := bounded.2.1 (0 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_constantcb21bbcb16 : 6≤bounds "constantcb21bbcb16" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [6] (j,PUnit.unit) < bounds "constantcb21bbcb16" := bounded.2.1 (1 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_out : 256≤bounds "out" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "out" := bounded.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vfill : 2≤bounds "vfill" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [2] (j,PUnit.unit) < bounds "vfill" := bounded.2.2.2 (0 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vselect_scatter : 256≤bounds "vselect_scatter" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "vselect_scatter" := bounded.2.2.2 (1 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vfill_1 : 2≤bounds "vfill_1" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [2] (j,PUnit.unit) < bounds "vfill_1" := bounded.2.2.2 (2 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vselect_scatter_1 : 256≤bounds "vselect_scatter_1" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "vselect_scatter_1" := bounded.2.2.2 (3 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vfill_2 : 2≤bounds "vfill_2" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [2] (j,PUnit.unit) < bounds "vfill_2" := bounded.2.2.2 (4 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vselect_scatter_2 : 256≤bounds "vselect_scatter_2" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "vselect_scatter_2" := bounded.2.2.2 (5 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmul : 256≤bounds "vmul" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "vmul" := bounded.2.2.2 (6 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vsub : 5≤bounds "candidate_vsub" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [5] (j,PUnit.unit) < bounds "candidate_vsub" := bounded.2.2.2 (7 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vremainder : 5≤bounds "candidate_vremainder" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [5] (j,PUnit.unit) < bounds "candidate_vremainder" := bounded.2.2.2 (8 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vindex_fill : 256≤bounds "candidate_vindex_fill" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "candidate_vindex_fill" := bounded.2.2.2 (9 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vfill : 2≤bounds "candidate_vfill" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [2] (j,PUnit.unit) < bounds "candidate_vfill" := bounded.2.2.2 (10 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vselect_scatter : 256≤bounds "candidate_vselect_scatter" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "candidate_vselect_scatter" := bounded.2.2.2 (11 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmul : 256≤bounds "candidate_vmul" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "candidate_vmul" := bounded.2.2.2 (12 : Fin 13) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation α := {kernel := source Bool.false,backend := model M,pids := fun _ => 0}
  let seed := job.initial initial
  have constants : ∀ j : Fin 6, Cell.read .int (seed.mem "constantcb21bbcb16" j.val) =
      ([0,16,48,80,128,128] : List Int).getD j.val 0 := by
    intro j
    have h := inputsRead (1 : Fin 2) (j,PUnit.unit) trivial
    change Cell.read .int (initial.mem "constantcb21bbcb16" (TileShape.linearIndex [6] (j,PUnit.unit))) = vals (1 : Fin 2) (j,PUnit.unit) at h
    have hv := permitted.1 j
    have hm := congrFun (congrFun (Invocation.initial_mem job initial) "constantcb21bbcb16") j.val
    change Cell.read .int ((job.initial initial).mem "constantcb21bbcb16" j.val) = _
    rw [hm]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h.trans hv
  obtain ⟨left⟩ : Nonempty (OriginalTrace M 256 seed) := ⟨originalTrace M 256 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace M 256 seed) := ⟨candidateTrace M 256 seed⟩
  refine ⟨?_,?_,left.s7,right.s6,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe M 256 (by decide) bounds h_input0 h_constantcb21bbcb16 h_vfill h_vselect_scatter h_vfill_1 h_vselect_scatter_1 h_vfill_2 h_vselect_scatter_2 h_vmul h_out seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe M 256 (by decide) bounds h_input0 h_constantcb21bbcb16 h_candidate_vsub h_candidate_vremainder h_candidate_vindex_fill h_candidate_vfill h_candidate_vselect_scatter h_candidate_vmul h_out seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,runSchedule_singleton,Invocation.run,FP.Structural.exec,source] using original_trace_run M 256 seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,runSchedule_singleton,Invocation.run,FP.Structural.exec,source] using candidate_trace_run M 256 seed right
  · intro o j _
    have ho : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s7.mem "out" (TileShape.linearIndex [256] j)) =
      mapCell id (right.s6.mem "out" (TileShape.linearIndex [256] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (same_output M 256 (by decide) seed constants left right j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have o0 := outside_of_lanes (n := 2) q "vfill" offset fun k => by
      have h : q≠"vfill" ∨ offset≠TileShape.linearIndex [2] (k,PUnit.unit) := outside.2 (0 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 256) q "vselect_scatter" offset fun k => by
      have h : q≠"vselect_scatter" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (1 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o2 := outside_of_lanes (n := 2) q "vfill_1" offset fun k => by
      have h : q≠"vfill_1" ∨ offset≠TileShape.linearIndex [2] (k,PUnit.unit) := outside.2 (2 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o3 := outside_of_lanes (n := 256) q "vselect_scatter_1" offset fun k => by
      have h : q≠"vselect_scatter_1" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (3 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o4 := outside_of_lanes (n := 2) q "vfill_2" offset fun k => by
      have h : q≠"vfill_2" ∨ offset≠TileShape.linearIndex [2] (k,PUnit.unit) := outside.2 (4 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o5 := outside_of_lanes (n := 256) q "vselect_scatter_2" offset fun k => by
      have h : q≠"vselect_scatter_2" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (5 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o6 := outside_of_lanes (n := 256) q "vmul" offset fun k => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (6 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o7 := outside_of_lanes (n := 256) q "out" offset fun k => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.1 (0 : Fin 1) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    exact (original_trace_frame M 256 seed left q offset o0 o1 o2 o3 o4 o5 o6 o7).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have o0 := outside_of_lanes (n := 5) q "candidate_vsub" offset fun k => by
      have h : q≠"candidate_vsub" ∨ offset≠TileShape.linearIndex [5] (k,PUnit.unit) := outside.2 (7 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 5) q "candidate_vremainder" offset fun k => by
      have h : q≠"candidate_vremainder" ∨ offset≠TileShape.linearIndex [5] (k,PUnit.unit) := outside.2 (8 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o2 := outside_of_lanes (n := 256) q "candidate_vindex_fill" offset fun k => by
      have h : q≠"candidate_vindex_fill" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (9 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o3 := outside_of_lanes (n := 2) q "candidate_vfill" offset fun k => by
      have h : q≠"candidate_vfill" ∨ offset≠TileShape.linearIndex [2] (k,PUnit.unit) := outside.2 (10 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o4 := outside_of_lanes (n := 256) q "candidate_vselect_scatter" offset fun k => by
      have h : q≠"candidate_vselect_scatter" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (11 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o5 := outside_of_lanes (n := 256) q "candidate_vmul" offset fun k => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (12 : Fin 13) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o6 := outside_of_lanes (n := 256) q "out" offset fun k => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.1 (0 : Fin 1) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    exact (candidate_trace_frame M 256 seed right q offset o0 o1 o2 o3 o4 o5 o6).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)

#axiomsClean same_output
#axiomsClean original_trace_safe
#axiomsClean candidate_trace_safe
#axiomsClean equivalent
#print_fp_assumptions equivalent
end
end VeriTile.Bench.PretrainKernels.local_mtp_tail_mask_open_fwd.SourceGraph

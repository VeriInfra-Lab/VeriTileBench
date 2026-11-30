import bench.support.FP.MTPRollForward
import VeriTile.Meta.StatementAudit
namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_fwd.SourceGraph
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
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(2)) * $(128)) + (((r2_z % $(128)) + $(1)) % $(128))), dtype=tl.bfloat16), [$(n)])
    for r2_lane in range($(4)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(4)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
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
    setup n ++ ([.forRangeDyn "r2_lane" (.constNat 0) (.constNat 4) (.constNat 1) (body n)] ++ tail n) := by rfl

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
def initialValues {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : Values α .bf16 [n] :=
  fun i => Cell.read .bf16 (initial.mem "input0" (i.1.val/128%2*128+(i.1.val%128+1)%128))
def nextValues {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat)
    (initial : State α) (values : Values α .bf16 [n]) : Values α .bf16 [n] :=
  fun i => if Cell.read .int (initial.mem "candidate_vremainder" (lane%4)) = Int.ofNat (i.1.val%128)
    then zeroValue M else values i

theorem setup_z {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    (setupExecution M n initial).val.regs .nat [n] "r2_z" = some (fun i => i.1.val) := by
  simp [setupExecution,State.setReg]

theorem setup_value {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    (setupExecution M n initial).val.regs .bf16 [n] "r2_value" = some (initialValues M n initial) := by
  simp [setupExecution,State.setReg,initialValues,model,FP.MTPRollForward.model,ofFloat,toFloat,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  funext i
  exact congrArg (fun position : Nat => Cell.read .bf16 (initial.mem "input0" position)) (by omega)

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
  (List.range count).foldl (fun values lane => nextValues M n lane initial values) (initialValues M n initial)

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
  final : State α
  h0 : run (model M) (setup n) initial = some t0.state
  h1 : run (model M) (body n) (t0.state.setReg "r2_lane" .nat [] (fun _ => 0)) = some t1.state
  h2 : run (model M) (body n) (t1.state.setReg "r2_lane" .nat [] (fun _ => 1)) = some t2.state
  h3 : run (model M) (body n) (t2.state.setReg "r2_lane" .nat [] (fun _ => 2)) = some t3.state
  h4 : run (model M) (body n) (t3.state.setReg "r2_lane" .nat [] (fun _ => 3)) = some t4.state
  ht : run (model M) (tail n) t4.state = some final

def trace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : Trace M n initial := by
  obtain ⟨t0,h0⟩ := setupState M n initial
  obtain ⟨t1,h1⟩ := stepState M n initial 0 t0
  obtain ⟨t2,h2⟩ := stepState M n initial 1 t1
  obtain ⟨t3,h3⟩ := stepState M n initial 2 t2
  obtain ⟨t4,h4⟩ := stepState M n initial 3 t3
  obtain ⟨final,ht⟩ := tailExecution M n t4.state (expected M n initial 4) t4.z t4.value
  exact ⟨t0,t1,t2,t3,t4,final,h0,h1,h2,h3,h4,ht⟩

theorem trace_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (t : Trace M n initial) :
    run (model M) (candidate2 n).surfaceBody initial = some t.final := by
  rw [decomposition,run_append,t.h0]
  simp only [Option.bind_some,List.cons_append,List.nil_append,run,step,evalOp_unfold]
  change ((range (model M) "r2_lane" 0 4 1 (body n) t.t0.state) >>= fun z => run (model M) (tail n) z) = some t.final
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
    t.final.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (expected M n initial 4 (i,PUnit.unit)) := by
  have eq : t.final = (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).val :=
    Option.some.inj (t.ht.symm.trans (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).property)
  rw [eq]
  exact tail_at M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value i

theorem trace_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : Trace M n initial) (q : RegionName) (offset : Nat)
    (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    t.final.mem q offset = initial.mem q offset := by
  have eq : t.final = (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).val :=
    Option.some.inj (t.ht.symm.trans (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).property)
  rw [eq,tail_frame M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value q offset outside]
  exact congrFun (congrFun t.t4.mem q) offset

def execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidate2 n).surfaceBody initial = some t} :=
  ⟨(trace M n initial).final,trace_run M n initial (trace M n initial)⟩

theorem execution_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (execution M n initial).val.mem "candidate_vindex_fill" i.val =
      Cell.mk .bf16 (expected M n initial 4 (i,PUnit.unit)) :=
  trace_at M n initial (trace M n initial) i

theorem execution_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset :=
  trace_frame M n initial (trace M n initial) q offset outside


theorem setup_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (initial : State α) :
    Safety.traceSafeList (model M) bounds (setup n) initial := by
  simp [setup,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals first | exact True.intro | (intro i; refine Nat.lt_of_lt_of_le ?_ hx; have hi := i.isLt; omega)

theorem body_safe {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat)
    (bounds : RegionName → Nat) (hr : 4≤bounds "candidate_vremainder")
    (initial : State α) (values : Values α .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    Safety.traceSafeList (model M) bounds (body n) (initial.setReg "r2_lane" .nat [] (fun _ => lane)) := by
  simp [body,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,hz,hv]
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
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,hz,hv]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals first | exact True.intro | (intro i; exact Nat.lt_of_lt_of_le i.isLt hw)

theorem loop_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (t : Trace M n initial) :
    range (model M) "r2_lane" 0 4 1 (body n) t.t0.state = some t.t4.state := by
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h1,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h2,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h3,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h4,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp

theorem trace_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounds : RegionName → Nat) (hr : 4≤bounds "candidate_vremainder")
    (hw : n≤bounds "candidate_vindex_fill") (hx : 256≤bounds "input0") (initial : State α) (t : Trace M n initial) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  rw [decomposition,Safety.traceSafeList_append]
  refine ⟨setup_safe M n bounds hx initial,?_⟩
  intro z hz
  have ez : z=t.t0.state := Option.some.inj (hz.symm.trans t.h0)
  subst z
  have safeRange : Safety.rangeSafe (model M) bounds "r2_lane" 0 4 1 (body n) t.t0.state := by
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
    simp
  simp only [List.cons_append,List.nil_append]
  apply Safety.traceSafeList_cons_intro
  · simpa [Safety.stepSafe,Safety.safeOp,evalOp_unfold] using safeRange
  · intro out executed
    simp only [step,evalOp_unfold,Option.bind_eq_bind,Option.bind_some] at executed
    change range (model M) "r2_lane" 0 4 1 (body n) t.t0.state = some out at executed
    have eq : out=t.t4.state := Option.some.inj (executed.symm.trans (loop_run M n initial t))
    subst out
    exact tail_safe M n bounds hw t.t4.state (expected M n initial 4) t.t4.z t.t4.value

#axiomsClean trace_safe
end FillLoop

def originalSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r0_z = tl.arange($(32))
    r0_value = tl.where((r0_z % $(16)) < $(15), tl.load($(input0_ptr) + ((((r0_z / $(16)) % $(2)) * $(128)) + ((((r0_z % $(16)) - $(0)) + $(1)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(32)])
    tl.store($(vcat_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(64))
    r1_value = tl.where((r1_z % $(32)) < $(31), tl.load($(input0_ptr) + ((((r1_z / $(32)) % $(2)) * $(128)) + ((((r1_z % $(32)) - $(0)) + $(17)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(64)])
    tl.store($(vcat_1_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(64))
    r2_value = tl.where((r2_z % $(32)) < $(31), tl.load($(input0_ptr) + ((((r2_z / $(32)) % $(2)) * $(128)) + ((((r2_z % $(32)) - $(0)) + $(49)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(64)])
    tl.store($(vcat_2_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(96))
    r3_value = tl.where((r3_z % $(48)) < $(47), tl.load($(input0_ptr) + ((((r3_z / $(48)) % $(2)) * $(128)) + ((((r3_z % $(48)) - $(0)) + $(81)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(96)])
    tl.store($(vcat_3_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(n))
    r4_value = tl.where((r4_z % $(128)) < $(16), tl.load($(vcat_ptr) + ((((r4_z / $(128)) % $(2)) * $(16)) + (((r4_z % $(128)) - $(0)) % $(16))), dtype=tl.bfloat16), tl.where((r4_z % $(128)) < $(48), tl.load($(vcat_1_ptr) + ((((r4_z / $(128)) % $(2)) * $(32)) + (((r4_z % $(128)) - $(16)) % $(32))), dtype=tl.bfloat16), tl.where((r4_z % $(128)) < $(80), tl.load($(vcat_2_ptr) + ((((r4_z / $(128)) % $(2)) * $(32)) + (((r4_z % $(128)) - $(48)) % $(32))), dtype=tl.bfloat16), tl.load($(vcat_3_ptr) + ((((r4_z / $(128)) % $(2)) * $(48)) + (((r4_z % $(128)) - $(80)) % $(48))), dtype=tl.bfloat16))))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vcat_4_ptr) + r4_z, r4_value)
    z = tl.arange($(n))
    value = tl.load($(vcat_4_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r0_z = tl.arange($(32))
    r0_value = tl.where((r0_z % $(16)) < $(15), tl.load($(input0_ptr) + ((((r0_z / $(16)) % $(2)) * $(128)) + ((((r0_z % $(16)) - $(0)) + $(1)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(32)])
    tl.store($(vcat_ptr) + r0_z, r0_value)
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
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r1_z = tl.arange($(64))
    r1_value = tl.where((r1_z % $(32)) < $(31), tl.load($(input0_ptr) + ((((r1_z / $(32)) % $(2)) * $(128)) + ((((r1_z % $(32)) - $(0)) + $(17)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(64)])
    tl.store($(vcat_1_ptr) + r1_z, r1_value)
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
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r2_z = tl.arange($(64))
    r2_value = tl.where((r2_z % $(32)) < $(31), tl.load($(input0_ptr) + ((((r2_z / $(32)) % $(2)) * $(128)) + ((((r2_z % $(32)) - $(0)) + $(49)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(64)])
    tl.store($(vcat_2_ptr) + r2_z, r2_value)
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
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r3_z = tl.arange($(96))
    r3_value = tl.where((r3_z % $(48)) < $(47), tl.load($(input0_ptr) + ((((r3_z / $(48)) % $(2)) * $(128)) + ((((r3_z % $(48)) - $(0)) + $(81)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(96)])
    tl.store($(vcat_3_ptr) + r3_z, r3_value)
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
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.where((r4_z % $(128)) < $(16), tl.load($(vcat_ptr) + ((((r4_z / $(128)) % $(2)) * $(16)) + (((r4_z % $(128)) - $(0)) % $(16))), dtype=tl.bfloat16), tl.where((r4_z % $(128)) < $(48), tl.load($(vcat_1_ptr) + ((((r4_z / $(128)) % $(2)) * $(32)) + (((r4_z % $(128)) - $(16)) % $(32))), dtype=tl.bfloat16), tl.where((r4_z % $(128)) < $(80), tl.load($(vcat_2_ptr) + ((((r4_z / $(128)) % $(2)) * $(32)) + (((r4_z % $(128)) - $(48)) % $(32))), dtype=tl.bfloat16), tl.load($(vcat_3_ptr) + ((((r4_z / $(128)) % $(2)) * $(48)) + (((r4_z % $(128)) - $(80)) % $(48))), dtype=tl.bfloat16))))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vcat_4_ptr) + r4_z, r4_value)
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
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vcat_4_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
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

theorem original_stages (n : Nat) : (originalSource n).surfaceBody =
    (original0 n).surfaceBody ++ ((original1 n).surfaceBody ++ ((original2 n).surfaceBody ++ ((original3 n).surfaceBody ++ ((original4 n).surfaceBody ++ ((original5 n).surfaceBody))))) := by rfl

def candidateSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  triton {
    r0_z = tl.arange($(4))
    r0_value = (tl.load($(constant53d3e3c65e_ptr) + (r0_z + $(1)), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(4)])
    tl.store($(candidate_vsub_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(4))
    r1_value = (tl.load($(candidate_vsub_ptr) + r1_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(4)])
    tl.store($(candidate_vremainder_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(2)) * $(128)) + (((r2_z % $(128)) + $(1)) % $(128))), dtype=tl.bfloat16), [$(n)])
    for r2_lane in range($(4)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(4)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
    }
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vindex_fill_ptr) + r2_z, r2_value)
    z = tl.arange($(n))
    value = tl.load($(candidate_vindex_fill_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  triton {
    r0_z = tl.arange($(4))
    r0_value = (tl.load($(constant53d3e3c65e_ptr) + (r0_z + $(1)), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(4)])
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
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  triton {
    r1_z = tl.arange($(4))
    r1_value = (tl.load($(candidate_vsub_ptr) + r1_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(4)])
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
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(2)) * $(128)) + (((r2_z % $(128)) + $(1)) % $(128))), dtype=tl.bfloat16), [$(n)])
    for r2_lane in range($(4)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(4)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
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
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_ptr : RegionName := "candidate_vindex_fill"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vindex_fill_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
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

theorem candidate_stages (n : Nat) : (candidateSource n).surfaceBody =
    (candidate0 n).surfaceBody ++ ((candidate1 n).surfaceBody ++ ((candidate2 n).surfaceBody ++ ((candidate3 n).surfaceBody))) := by rfl

def zeroValue {α : Type} (M : Algebra α) := M.cast none .real .bf16 (M.literal none .real 0.0)
def ordinaryIndex (z : Nat) := z/128%2*128+z%128
def truncRem (a : Int) : Int := a-if a<0 then -(128*((-a)/128)) else 128*(a/128)
def shifted {α : Type} [Inhabited α] (initial : State α) (z : Nat) : α :=
  Cell.read .bf16 (initial.mem "input0" (z/128%2*128+(z%128+1)%128))

theorem original0_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 32) :
    (original0Execution M n initial).val.mem "vcat" i.val = Cell.mk .bf16 (if i.val%16<15 then Cell.read .bf16 (initial.mem "input0" (i.val/16%2*128+(i.val%16+1)%128)) else zeroValue M) := by
  simp only [original0Execution]
  rw [dense_at 32 "vcat" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original0_at

theorem original1_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 64) :
    (original1Execution M n initial).val.mem "vcat_1" i.val = Cell.mk .bf16 (if i.val%32<31 then Cell.read .bf16 (initial.mem "input0" (i.val/32%2*128+(i.val%32+17)%128)) else zeroValue M) := by
  simp only [original1Execution]
  rw [dense_at 64 "vcat_1" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original1_at

theorem original2_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 64) :
    (original2Execution M n initial).val.mem "vcat_2" i.val = Cell.mk .bf16 (if i.val%32<31 then Cell.read .bf16 (initial.mem "input0" (i.val/32%2*128+(i.val%32+49)%128)) else zeroValue M) := by
  simp only [original2Execution]
  rw [dense_at 64 "vcat_2" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original2_at

theorem original3_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 96) :
    (original3Execution M n initial).val.mem "vcat_3" i.val = Cell.mk .bf16 (if i.val%48<47 then Cell.read .bf16 (initial.mem "input0" (i.val/48%2*128+(i.val%48+81)%128)) else zeroValue M) := by
  simp only [original3Execution]
  rw [dense_at 96 "vcat_3" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original3_at

theorem original4_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original4Execution M n initial).val.mem "vcat_4" i.val = Cell.mk .bf16 (if i.val%128<16 then Cell.read .bf16 (initial.mem "vcat" (i.val/128%2*16+(i.val%128-0)%16)) else (if i.val%128<48 then Cell.read .bf16 (initial.mem "vcat_1" (i.val/128%2*32+(i.val%128-16)%32)) else (if i.val%128<80 then Cell.read .bf16 (initial.mem "vcat_2" (i.val/128%2*32+(i.val%128-48)%32)) else (Cell.read .bf16 (initial.mem "vcat_3" (i.val/128%2*48+(i.val%128-80)%48)))))) := by
  simp only [original4Execution]
  rw [dense_at n "vcat_4" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original4_at

theorem original5_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (original5Execution M n initial).val.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "vcat_4" (ordinaryIndex i.val))) := by
  simp only [original5Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original5_at

theorem candidate0_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 4) :
    (candidate0Execution M n initial).val.mem "candidate_vsub" i.val = Cell.mk .int (Cell.read .int (initial.mem "constant53d3e3c65e" (i.val+1))-1) := by
  simp only [candidate0Execution]
  rw [dense_at 4 "candidate_vsub" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate0_at

theorem candidate1_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin 4) :
    (candidate1Execution M n initial).val.mem "candidate_vremainder" i.val = Cell.mk .int (truncRem (Cell.read .int (initial.mem "candidate_vsub" i.val))) := by
  simp only [candidate1Execution]
  rw [dense_at 4 "candidate_vremainder" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate1_at

theorem candidate2_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (candidate2Execution M n initial).val.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (if Cell.read .int (initial.mem "candidate_vremainder" 3)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 2)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 1)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 0)=Int.ofNat (i.val%128) then zeroValue M else (shifted initial i.val))))) := by
  simp only [candidate2Execution]
  rw [FillLoop.execution_at]
  simp [FillLoop.expected,List.range_succ,List.foldl_append,FillLoop.nextValues,
    FillLoop.initialValues,FillLoop.zeroValue,zeroValue,shifted]
#axiomsClean candidate2_at

theorem candidate3_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (i : Fin n) :
    (candidate3Execution M n initial).val.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vindex_fill" (ordinaryIndex i.val))) := by
  simp only [candidate3Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  try simp [zeroValue,ordinaryIndex,model,FP.MTPRollForward.model,Cell.read_same,ofFloat,toFloat,
    integralMod,integralFloorDiv,truncRem,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate3_at

theorem original0_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat" ∨ 32≤offset) :
    (original0Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original0Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 32 "vcat" _ _ q offset outside

theorem original0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat" ∨ 32≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original0Execution M n initial).val := Option.some.inj (executed.symm.trans (original0Execution M n initial).property)
  rw [eq]
  exact original0_frame M n initial q offset outside

theorem original0_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original0 n).surfaceBody initial = some final) (i : Fin 32) :
    final.mem "vcat" i.val = Cell.mk .bf16 (if i.val%16<15 then Cell.read .bf16 (initial.mem "input0" (i.val/16%2*128+(i.val%16+1)%128)) else zeroValue M) := by
  have eq : final = (original0Execution M n initial).val := Option.some.inj (executed.symm.trans (original0Execution M n initial).property)
  rw [eq]
  exact original0_at M n initial i

theorem original1_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_1" ∨ 64≤offset) :
    (original1Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original1Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 64 "vcat_1" _ _ q offset outside

theorem original1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_1" ∨ 64≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original1Execution M n initial).val := Option.some.inj (executed.symm.trans (original1Execution M n initial).property)
  rw [eq]
  exact original1_frame M n initial q offset outside

theorem original1_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original1 n).surfaceBody initial = some final) (i : Fin 64) :
    final.mem "vcat_1" i.val = Cell.mk .bf16 (if i.val%32<31 then Cell.read .bf16 (initial.mem "input0" (i.val/32%2*128+(i.val%32+17)%128)) else zeroValue M) := by
  have eq : final = (original1Execution M n initial).val := Option.some.inj (executed.symm.trans (original1Execution M n initial).property)
  rw [eq]
  exact original1_at M n initial i

theorem original2_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_2" ∨ 64≤offset) :
    (original2Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original2Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 64 "vcat_2" _ _ q offset outside

theorem original2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_2" ∨ 64≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original2Execution M n initial).val := Option.some.inj (executed.symm.trans (original2Execution M n initial).property)
  rw [eq]
  exact original2_frame M n initial q offset outside

theorem original2_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original2 n).surfaceBody initial = some final) (i : Fin 64) :
    final.mem "vcat_2" i.val = Cell.mk .bf16 (if i.val%32<31 then Cell.read .bf16 (initial.mem "input0" (i.val/32%2*128+(i.val%32+49)%128)) else zeroValue M) := by
  have eq : final = (original2Execution M n initial).val := Option.some.inj (executed.symm.trans (original2Execution M n initial).property)
  rw [eq]
  exact original2_at M n initial i

theorem original3_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_3" ∨ 96≤offset) :
    (original3Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original3Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 96 "vcat_3" _ _ q offset outside

theorem original3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_3" ∨ 96≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original3Execution M n initial).val := Option.some.inj (executed.symm.trans (original3Execution M n initial).property)
  rw [eq]
  exact original3_frame M n initial q offset outside

theorem original3_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original3 n).surfaceBody initial = some final) (i : Fin 96) :
    final.mem "vcat_3" i.val = Cell.mk .bf16 (if i.val%48<47 then Cell.read .bf16 (initial.mem "input0" (i.val/48%2*128+(i.val%48+81)%128)) else zeroValue M) := by
  have eq : final = (original3Execution M n initial).val := Option.some.inj (executed.symm.trans (original3Execution M n initial).property)
  rw [eq]
  exact original3_at M n initial i

theorem original4_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_4" ∨ n≤offset) :
    (original4Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original4Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "vcat_4" _ _ q offset outside

theorem original4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vcat_4" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original4Execution M n initial).val := Option.some.inj (executed.symm.trans (original4Execution M n initial).property)
  rw [eq]
  exact original4_frame M n initial q offset outside

theorem original4_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original4 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vcat_4" i.val = Cell.mk .bf16 (if i.val%128<16 then Cell.read .bf16 (initial.mem "vcat" (i.val/128%2*16+(i.val%128-0)%16)) else (if i.val%128<48 then Cell.read .bf16 (initial.mem "vcat_1" (i.val/128%2*32+(i.val%128-16)%32)) else (if i.val%128<80 then Cell.read .bf16 (initial.mem "vcat_2" (i.val/128%2*32+(i.val%128-48)%32)) else (Cell.read .bf16 (initial.mem "vcat_3" (i.val/128%2*48+(i.val%128-80)%48)))))) := by
  have eq : final = (original4Execution M n initial).val := Option.some.inj (executed.symm.trans (original4Execution M n initial).property)
  rw [eq]
  exact original4_at M n initial i

theorem original5_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    (original5Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original5Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "out" _ _ q offset outside

theorem original5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original5Execution M n initial).val := Option.some.inj (executed.symm.trans (original5Execution M n initial).property)
  rw [eq]
  exact original5_frame M n initial q offset outside

theorem original5_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (original5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "vcat_4" (ordinaryIndex i.val))) := by
  have eq : final = (original5Execution M n initial).val := Option.some.inj (executed.symm.trans (original5Execution M n initial).property)
  rw [eq]
  exact original5_at M n initial i

structure OriginalTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  h0 : run (model M) (original0 n).surfaceBody initial = some s0
  h1 : run (model M) (original1 n).surfaceBody s0 = some s1
  h2 : run (model M) (original2 n).surfaceBody s1 = some s2
  h3 : run (model M) (original3 n).surfaceBody s2 = some s3
  h4 : run (model M) (original4 n).surfaceBody s3 = some s4
  h5 : run (model M) (original5 n).surfaceBody s4 = some s5

def originalTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : OriginalTrace M n initial := by
  obtain ⟨s0,h0⟩ := original0Execution M n initial
  obtain ⟨s1,h1⟩ := original1Execution M n s0
  obtain ⟨s2,h2⟩ := original2Execution M n s1
  obtain ⟨s3,h3⟩ := original3Execution M n s2
  obtain ⟨s4,h4⟩ := original4Execution M n s3
  obtain ⟨s5,h5⟩ := original5Execution M n s4
  exact ⟨s0,s1,s2,s3,s4,s5,h0,h1,h2,h3,h4,h5⟩

theorem original_trace_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : OriginalTrace M n initial) : run (model M) (originalSource n).surfaceBody initial = some t.s5 := by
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
  exact t.h5

#axiomsClean original_trace_run

theorem candidate0_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub" ∨ 4≤offset) :
    (candidate0Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate0Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 4 "candidate_vsub" _ _ q offset outside

theorem candidate0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub" ∨ 4≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate0Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M n initial).property)
  rw [eq]
  exact candidate0_frame M n initial q offset outside

theorem candidate0_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate0 n).surfaceBody initial = some final) (i : Fin 4) :
    final.mem "candidate_vsub" i.val = Cell.mk .int (Cell.read .int (initial.mem "constant53d3e3c65e" (i.val+1))-1) := by
  have eq : final = (candidate0Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M n initial).property)
  rw [eq]
  exact candidate0_at M n initial i

theorem candidate1_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ 4≤offset) :
    (candidate1Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate1Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame 4 "candidate_vremainder" _ _ q offset outside

theorem candidate1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ 4≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate1Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate1Execution M n initial).property)
  rw [eq]
  exact candidate1_frame M n initial q offset outside

theorem candidate1_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate1 n).surfaceBody initial = some final) (i : Fin 4) :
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
    final.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (if Cell.read .int (initial.mem "candidate_vremainder" 3)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 2)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 1)=Int.ofNat (i.val%128) then zeroValue M else (if Cell.read .int (initial.mem "candidate_vremainder" 0)=Int.ofNat (i.val%128) then zeroValue M else (shifted initial i.val))))) := by
  have eq : final = (candidate2Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate2Execution M n initial).property)
  rw [eq]
  exact candidate2_at M n initial i

theorem candidate3_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    (candidate3Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate3Execution]
  try rw [singleton_scatter_zero]
  exact dense_frame n "out" _ _ q offset outside

theorem candidate3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run (model M) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate3Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M n initial).property)
  rw [eq]
  exact candidate3_frame M n initial q offset outside

theorem candidate3_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial final : State α) (executed : run (model M) (candidate3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vindex_fill" (ordinaryIndex i.val))) := by
  have eq : final = (candidate3Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M n initial).property)
  rw [eq]
  exact candidate3_at M n initial i

structure CandidateTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  h0 : run (model M) (candidate0 n).surfaceBody initial = some s0
  h1 : run (model M) (candidate1 n).surfaceBody s0 = some s1
  h2 : run (model M) (candidate2 n).surfaceBody s1 = some s2
  h3 : run (model M) (candidate3 n).surfaceBody s2 = some s3

def candidateTrace {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) : CandidateTrace M n initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution M n initial
  obtain ⟨s1,h1⟩ := candidate1Execution M n s0
  obtain ⟨s2,h2⟩ := candidate2Execution M n s1
  obtain ⟨s3,h3⟩ := candidate3Execution M n s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem candidate_trace_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (t : CandidateTrace M n initial) : run (model M) (candidateSource n).surfaceBody initial = some t.s3 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3

#axiomsClean candidate_trace_run

theorem normalized (n : Nat) (bounded : n≤256) (i : Fin n) : ordinaryIndex i.val=i.val := by
  have hi := i.isLt
  simp only [ordinaryIndex]
  omega

def masked {α : Type} (M : Algebra α) (data : α) (col : Nat) :=
  if col=127 then zeroValue M else if col=79 then zeroValue M else
  if col=47 then zeroValue M else if col=15 then zeroValue M else data

theorem piece_indices (width base row col : Nat) (widths : width=16 ∨ width=32 ∨ width=48)
    (rowBound : row<2) (low : base≤col) (high : col<base+width) :
    (row*width+(col-base)%width)/width%2=row ∧
    (row*width+(col-base)%width)%width=col-base ∧
    row*width+(col-base)%width<2*width := by
  rcases widths with h|h|h
  all_goals subst width; omega

def nextData {α : Type} [Inhabited α] (initial : State α) (row col : Nat) : α :=
  Cell.read .bf16 (initial.mem "input0" (row*128+(col+1)%128))

theorem piece_payload {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (width base row col : Nat) (widths : width=16 ∨ width=32 ∨ width=48)
    (rowBound : row<2) (low : base≤col) (high : col<base+width) :
    (let address := row*width+(col-base)%width
     if address%width<width-1 then Cell.read .bf16
       (initial.mem "input0" (address/width%2*128+(address%width+(base+1))%128)) else zeroValue M) =
    (if col<base+width-1 then nextData initial row col else zeroValue M) := by
  obtain ⟨hr,hc,_⟩ := piece_indices width base row col widths rowBound low high
  dsimp only
  rw [hr,hc]
  have offset : col-base+(base+1)=col+1 := by omega
  rw [offset]
  have positive : 0<width := by rcases widths with h|h|h <;> omega
  have condition : col-base<width-1 ↔ col<base+width-1 := by omega
  simp only [condition,nextData]

theorem intervals_mask {α : Type} (M : Algebra α) (data : α) (col : Nat) (bound : col<128) :
    (if col<16 then (if col<15 then data else zeroValue M) else
     if col<48 then (if col<47 then data else zeroValue M) else
     if col<80 then (if col<79 then data else zeroValue M) else
       (if col<127 then data else zeroValue M)) = masked M data col := by
  unfold masked
  split_ifs <;> first | rfl | omega


def pieceValue {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (width base row col : Nat) : α :=
  let address := row*width+(col-base)%width
  if address%width<width-1 then Cell.read .bf16
    (initial.mem "input0" (address/width%2*128+(address%width+(base+1))%128)) else zeroValue M

theorem pieceValue_eq {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (width base row col : Nat) (widths : width=16 ∨ width=32 ∨ width=48)
    (rowBound : row<2) (low : base≤col) (high : col<base+width) :
    pieceValue M initial width base row col =
      (if col<base+width-1 then nextData initial row col else zeroValue M) :=
  piece_payload M initial width base row col widths rowBound low high

theorem original_value {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (initial : State α) (left : OriginalTrace M n initial) (i : Fin n) :
    left.s5.mem "out" i.val = Cell.mk .bf16 (masked M (shifted initial i.val) (i.val%128)) := by
  have p0 : ∀ k : Fin 32, left.s3.mem "vcat" k.val = Cell.mk .bf16 (if k.val%16<15 then Cell.read .bf16 (initial.mem "input0" (k.val/16%2*128+(k.val%16+1)%128)) else zeroValue M) := by
    intro k
    rw [original3_frame_run M n left.s2 left.s3 left.h3 "vcat" (k.val) (Or.inl (by decide))]
    rw [original2_frame_run M n left.s1 left.s2 left.h2 "vcat" (k.val) (Or.inl (by decide))]
    rw [original1_frame_run M n left.s0 left.s1 left.h1 "vcat" (k.val) (Or.inl (by decide))]
    rw [original0_at_run M n initial left.s0 left.h0 k]
    try rfl
  have p1 : ∀ k : Fin 64, left.s3.mem "vcat_1" k.val = Cell.mk .bf16 (if k.val%32<31 then Cell.read .bf16 (initial.mem "input0" (k.val/32%2*128+(k.val%32+17)%128)) else zeroValue M) := by
    intro k
    rw [original3_frame_run M n left.s2 left.s3 left.h3 "vcat_1" (k.val) (Or.inl (by decide))]
    rw [original2_frame_run M n left.s1 left.s2 left.h2 "vcat_1" (k.val) (Or.inl (by decide))]
    rw [original1_at_run M n left.s0 left.s1 left.h1 k]
    rw [original0_frame_run M n initial left.s0 left.h0 "input0" (k.val/32%2*128+(k.val%32+17)%128) (Or.inl (by decide))]
    try rfl
  have p2 : ∀ k : Fin 64, left.s3.mem "vcat_2" k.val = Cell.mk .bf16 (if k.val%32<31 then Cell.read .bf16 (initial.mem "input0" (k.val/32%2*128+(k.val%32+49)%128)) else zeroValue M) := by
    intro k
    rw [original3_frame_run M n left.s2 left.s3 left.h3 "vcat_2" (k.val) (Or.inl (by decide))]
    rw [original2_at_run M n left.s1 left.s2 left.h2 k]
    rw [original1_frame_run M n left.s0 left.s1 left.h1 "input0" (k.val/32%2*128+(k.val%32+49)%128) (Or.inl (by decide))]
    rw [original0_frame_run M n initial left.s0 left.h0 "input0" (k.val/32%2*128+(k.val%32+49)%128) (Or.inl (by decide))]
    try rfl
  have p3 : ∀ k : Fin 96, left.s3.mem "vcat_3" k.val = Cell.mk .bf16 (if k.val%48<47 then Cell.read .bf16 (initial.mem "input0" (k.val/48%2*128+(k.val%48+81)%128)) else zeroValue M) := by
    intro k
    rw [original3_at_run M n left.s2 left.s3 left.h3 k]
    rw [original2_frame_run M n left.s1 left.s2 left.h2 "input0" (k.val/48%2*128+(k.val%48+81)%128) (Or.inl (by decide))]
    rw [original1_frame_run M n left.s0 left.s1 left.h1 "input0" (k.val/48%2*128+(k.val%48+81)%128) (Or.inl (by decide))]
    rw [original0_frame_run M n initial left.s0 left.h0 "input0" (k.val/48%2*128+(k.val%48+81)%128) (Or.inl (by decide))]
    try rfl
  have cat : left.s4.mem "vcat_4" i.val = Cell.mk .bf16 (masked M (shifted initial i.val) (i.val%128)) := by
    rw [original4_at_run M n left.s3 left.s4 left.h4 i]
    let row := i.val/128%2
    let col := i.val%128
    have hr : row<2 := Nat.mod_lt _ (by decide)
    have hc : col<128 := Nat.mod_lt _ (by decide)
    have bound0 : row*16+(col-0)%16 < 32 := by
      have hm : (col-0)%16 < 16 := Nat.mod_lt _ (by decide)
      omega
    have read0 := p0 ⟨row*16+(col-0)%16,bound0⟩
    have bound1 : row*32+(col-16)%32 < 64 := by
      have hm : (col-16)%32 < 32 := Nat.mod_lt _ (by decide)
      omega
    have read1 := p1 ⟨row*32+(col-16)%32,bound1⟩
    have bound2 : row*32+(col-48)%32 < 64 := by
      have hm : (col-48)%32 < 32 := Nat.mod_lt _ (by decide)
      omega
    have read2 := p2 ⟨row*32+(col-48)%32,bound2⟩
    have bound3 : row*48+(col-80)%48 < 96 := by
      have hm : (col-80)%48 < 48 := Nat.mod_lt _ (by decide)
      omega
    have read3 := p3 ⟨row*48+(col-80)%48,bound3⟩
    rw [read0,read1,read2,read3]
    simp only [Cell.read_same]
    apply congrArg (Cell.mk .bf16)
    change (if col<16 then pieceValue M initial 16 0 row col else
      if col<48 then pieceValue M initial 32 16 row col else
      if col<80 then pieceValue M initial 32 48 row col else
        pieceValue M initial 48 80 row col) = masked M (nextData initial row col) col
    have same := intervals_mask M (nextData initial row col) col hc
    by_cases h0 : col<16
    · rw [if_pos h0,pieceValue_eq M initial 16 0 row col (Or.inl rfl) hr (by omega) (by omega)]
      simpa only [if_pos h0] using same
    · rw [if_neg h0]
      by_cases h1 : col<48
      · rw [if_pos h1,pieceValue_eq M initial 32 16 row col (Or.inr (Or.inl rfl)) hr (by omega) (by omega)]
        simpa only [if_neg h0,if_pos h1] using same
      · rw [if_neg h1]
        by_cases h2 : col<80
        · rw [if_pos h2,pieceValue_eq M initial 32 48 row col (Or.inr (Or.inl rfl)) hr (by omega) (by omega)]
          simpa only [if_neg h0,if_neg h1,if_pos h2] using same
        · rw [if_neg h2,pieceValue_eq M initial 48 80 row col (Or.inr (Or.inr rfl)) hr (by omega) (by omega)]
          simpa only [if_neg h0,if_neg h1,if_neg h2] using same
  rw [original5_at_run M n left.s4 left.s5 left.h5 i,normalized n bounded i,cat]
  rfl

theorem candidate_value {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (initial : State α)
    (constants : ∀ j : Fin 5, Cell.read .int (initial.mem "constant53d3e3c65e" j.val) =
      ([0,16,48,80,128] : List Int).getD j.val 0)
    (right : CandidateTrace M n initial) (i : Fin n) :
    right.s3.mem "out" i.val = Cell.mk .bf16 (masked M (shifted initial i.val) (i.val%128)) := by
  have c0 : ∀ k : Fin 4, right.s0.mem "candidate_vsub" k.val = Cell.mk .int (([15,47,79,127] : List Int).getD k.val 0) := by
    intro k
    rw [candidate0_at_run M n initial right.s0 right.h0 k]
    have bound : k.val+1<5 := by have h:=k.isLt; omega
    rw [constants ⟨k.val+1,bound⟩]
    fin_cases k <;> norm_num [List.getD]
  have c1 : ∀ k : Fin 4, right.s1.mem "candidate_vremainder" k.val = Cell.mk .int (([15,47,79,127] : List Int).getD k.val 0) := by
    intro k
    rw [candidate1_at_run M n right.s0 right.s1 right.h1 k,c0 k]
    simp only [Cell.read_same]
    fin_cases k <;> norm_num [List.getD,truncRem,integralMod,integralFloorDiv]
  have result : right.s2.mem "candidate_vindex_fill" i.val = Cell.mk .bf16 (masked M (shifted initial i.val) (i.val%128)) := by
    rw [candidate2_at_run M n right.s1 right.s2 right.h2 i]
    have r0 : right.s1.mem "candidate_vremainder" 0 = Cell.mk .int 15 := by simpa [List.getD] using c1 ⟨0,by decide⟩
    have r1 : right.s1.mem "candidate_vremainder" 1 = Cell.mk .int 47 := by simpa [List.getD] using c1 ⟨1,by decide⟩
    have r2 : right.s1.mem "candidate_vremainder" 2 = Cell.mk .int 79 := by simpa [List.getD] using c1 ⟨2,by decide⟩
    have r3 : right.s1.mem "candidate_vremainder" 3 = Cell.mk .int 127 := by simpa [List.getD] using c1 ⟨3,by decide⟩
    rw [r3,r2,r1,r0]
    simp only [Cell.read_same]
    have h15 : (15 : Int)=Int.ofNat (i.val%128) ↔ i.val%128=15 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    have h47 : (47 : Int)=Int.ofNat (i.val%128) ↔ i.val%128=47 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    have h79 : (79 : Int)=Int.ofNat (i.val%128) ↔ i.val%128=79 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    have h127 : (127 : Int)=Int.ofNat (i.val%128) ↔ i.val%128=127 := by
      exact ⟨fun h => (Int.ofNat.inj h).symm,fun h => congrArg Int.ofNat h.symm⟩
    simp only [h15,h47,h79,h127,masked]
    unfold shifted
    rw [candidate1_frame_run M n right.s0 right.s1 right.h1 "input0" (i.val/128%2*128+(i.val%128+1)%128) (Or.inl (by decide))]
    rw [candidate0_frame_run M n initial right.s0 right.h0 "input0" (i.val/128%2*128+(i.val%128+1)%128) (Or.inl (by decide))]
  rw [candidate3_at_run M n right.s2 right.s3 right.h3 i,normalized n bounded i,result]
  rfl

theorem same_output {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (initial : State α)
    (constants : ∀ j : Fin 5, Cell.read .int (initial.mem "constant53d3e3c65e" j.val) =
      ([0,16,48,80,128] : List Int).getD j.val 0)
    (left : OriginalTrace M n initial) (right : CandidateTrace M n initial) (i : Fin n) :
    left.s5.mem "out" i.val = right.s3.mem "out" i.val :=
  (original_value M n bounded initial left i).trans (candidate_value M n bounded initial constants right i).symm

#axiomsClean original_value
#axiomsClean candidate_value

theorem original0_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : 32≤bounds "vcat") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original0 n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original1_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : 64≤bounds "vcat_1") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original1 n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original2_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : 64≤bounds "vcat_2") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original2 n).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original3_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : 96≤bounds "vcat_3") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original3 n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original4_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 32≤bounds "vcat") (hr1 : 64≤bounds "vcat_1") (hr2 : 64≤bounds "vcat_2") (hr3 : 96≤bounds "vcat_3")
    (hw : n≤bounds "vcat_4") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original4 n).surfaceBody initial := by
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (exact Nat.lt_of_lt_of_le (by decide) hr1) | (exact Nat.lt_of_lt_of_le (by decide) hr2) | (exact Nat.lt_of_lt_of_le (by decide) hr3) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr1; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr2; have hi := i.isLt; omega)
    | (refine Nat.lt_of_lt_of_le ?_ hr3; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original5_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "vcat_4")
    (hw : n≤bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds (original5 n).surfaceBody initial := by
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate0_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 5≤bounds "constant53d3e3c65e")
    (hw : 4≤bounds "candidate_vsub") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate0 n).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate1_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 4≤bounds "candidate_vsub")
    (hw : 4≤bounds "candidate_vremainder") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate1 n).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem candidate2_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0") (hr1 : 4≤bounds "candidate_vremainder")
    (hw : n≤bounds "candidate_vindex_fill") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  obtain ⟨t⟩ : Nonempty (FillLoop.Trace M n initial) := ⟨FillLoop.trace M n initial⟩
  exact FillLoop.trace_safe M n bounds hr1 hw hr0 initial t

theorem candidate3_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "candidate_vindex_fill")
    (hw : n≤bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidate3 n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,ComputeDType.eraseDType]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (by decide) hw) | (exact Nat.lt_of_lt_of_le (by decide) hr0) | (intro i; first
    | (refine Nat.lt_of_lt_of_le ?_ hr0; have hi := i.isLt; omega)
    | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem original_trace_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (t : OriginalTrace M n initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vcat" ∨ 32≤offset)
    (h1 : q≠"vcat_1" ∨ 64≤offset)
    (h2 : q≠"vcat_2" ∨ 64≤offset)
    (h3 : q≠"vcat_3" ∨ 96≤offset)
    (h4 : q≠"vcat_4" ∨ n≤offset)
    (h5 : q≠"out" ∨ n≤offset)
    : t.s5.mem q offset = initial.mem q offset := by
  rw [original5_frame_run M n t.s4 t.s5 t.h5 q offset h5]
  rw [original4_frame_run M n t.s3 t.s4 t.h4 q offset h4]
  rw [original3_frame_run M n t.s2 t.s3 t.h3 q offset h3]
  rw [original2_frame_run M n t.s1 t.s2 t.h2 q offset h2]
  rw [original1_frame_run M n t.s0 t.s1 t.h1 q offset h1]
  rw [original0_frame_run M n initial t.s0 t.h0 q offset h0]

theorem original_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (hc : 5≤bounds "constant53d3e3c65e")
    (h0 : 32≤bounds "vcat")
    (h1 : 64≤bounds "vcat_1")
    (h2 : 64≤bounds "vcat_2")
    (h3 : 96≤bounds "vcat_3")
    (h4 : n≤bounds "vcat_4")
    (h5 : n≤bounds "out")
    (initial : State α) (t : OriginalTrace M n initial) :
    Safety.traceSafeList (model M) bounds (originalSource n).surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe M n bounded bounds hx h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M n bounded bounds hx h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe M n bounded bounds hx h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe M n bounded bounds hx h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe M n bounded bounds h0 h1 h2 h3 h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  exact original5_safe M n bounded bounds h4 h5 t.s4

theorem candidate_trace_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (initial : State α) (t : CandidateTrace M n initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_vsub" ∨ 4≤offset)
    (h1 : q≠"candidate_vremainder" ∨ 4≤offset)
    (h2 : q≠"candidate_vindex_fill" ∨ n≤offset)
    (h3 : q≠"out" ∨ n≤offset)
    : t.s3.mem q offset = initial.mem q offset := by
  rw [candidate3_frame_run M n t.s2 t.s3 t.h3 q offset h3]
  rw [candidate2_frame_run M n t.s1 t.s2 t.h2 q offset h2]
  rw [candidate1_frame_run M n t.s0 t.s1 t.h1 q offset h1]
  rw [candidate0_frame_run M n initial t.s0 t.h0 q offset h0]

theorem candidate_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (hc : 5≤bounds "constant53d3e3c65e")
    (h0 : 4≤bounds "candidate_vsub")
    (h1 : 4≤bounds "candidate_vremainder")
    (h2 : n≤bounds "candidate_vindex_fill")
    (h3 : n≤bounds "out")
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
  refine ⟨candidate2_safe M n bounded bounds hx h1 h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact candidate3_safe M n bounded bounds h2 h3 t.s2


def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource 256 else originalSource 256

def io (α : Type) : ProgramIO α α where
  inputs := [⟨.bf16,[256],"input0"⟩, ⟨.int,[5],"constant53d3e3c65e"⟩]
  outputs := [⟨.bf16,[256],"out"⟩]
  scratch := [⟨.bf16,[32],"vcat"⟩, ⟨.bf16,[64],"vcat_1"⟩, ⟨.bf16,[64],"vcat_2"⟩, ⟨.bf16,[96],"vcat_3"⟩, ⟨.bf16,[256],"vcat_4"⟩, ⟨.int,[4],"candidate_vsub"⟩, ⟨.int,[4],"candidate_vremainder"⟩, ⟨.bf16,[256],"candidate_vindex_fill"⟩]
  buffers := ["input0", "constant53d3e3c65e", "out", "vcat", "vcat_1", "vcat_2", "vcat_3", "vcat_4", "candidate_vsub", "candidate_vremainder", "candidate_vindex_fill"]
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
  ∀ j : Fin 5, vals (1 : Fin 2) (j,PUnit.unit) = ([0,16,48,80,128] : List Int).getD j.val 0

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
  have h_constant53d3e3c65e : 5≤bounds "constant53d3e3c65e" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [5] (j,PUnit.unit) < bounds "constant53d3e3c65e" := bounded.2.1 (1 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_out : 256≤bounds "out" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "out" := bounded.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vcat : 32≤bounds "vcat" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [32] (j,PUnit.unit) < bounds "vcat" := bounded.2.2.2 (0 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vcat_1 : 64≤bounds "vcat_1" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vcat_1" := bounded.2.2.2 (1 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vcat_2 : 64≤bounds "vcat_2" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vcat_2" := bounded.2.2.2 (2 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vcat_3 : 96≤bounds "vcat_3" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [96] (j,PUnit.unit) < bounds "vcat_3" := bounded.2.2.2 (3 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vcat_4 : 256≤bounds "vcat_4" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "vcat_4" := bounded.2.2.2 (4 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vsub : 4≤bounds "candidate_vsub" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [4] (j,PUnit.unit) < bounds "candidate_vsub" := bounded.2.2.2 (5 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vremainder : 4≤bounds "candidate_vremainder" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [4] (j,PUnit.unit) < bounds "candidate_vremainder" := bounded.2.2.2 (6 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vindex_fill : 256≤bounds "candidate_vindex_fill" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "candidate_vindex_fill" := bounded.2.2.2 (7 : Fin 8) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation α := {kernel := source Bool.false,backend := model M,pids := fun _ => 0}
  let seed := job.initial initial
  have constants : ∀ j : Fin 5, Cell.read .int (seed.mem "constant53d3e3c65e" j.val) =
      ([0,16,48,80,128] : List Int).getD j.val 0 := by
    intro j
    have h := inputsRead (1 : Fin 2) (j,PUnit.unit) trivial
    change Cell.read .int (initial.mem "constant53d3e3c65e" (TileShape.linearIndex [5] (j,PUnit.unit))) = vals (1 : Fin 2) (j,PUnit.unit) at h
    have hv := permitted.1 j
    have hm := congrFun (congrFun (Invocation.initial_mem job initial) "constant53d3e3c65e") j.val
    change Cell.read .int ((job.initial initial).mem "constant53d3e3c65e" j.val) = _
    rw [hm]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h.trans hv
  obtain ⟨left⟩ : Nonempty (OriginalTrace M 256 seed) := ⟨originalTrace M 256 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace M 256 seed) := ⟨candidateTrace M 256 seed⟩
  refine ⟨?_,?_,left.s5,right.s3,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe M 256 (by decide) bounds h_input0 h_constant53d3e3c65e h_vcat h_vcat_1 h_vcat_2 h_vcat_3 h_vcat_4 h_out seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe M 256 (by decide) bounds h_input0 h_constant53d3e3c65e h_candidate_vsub h_candidate_vremainder h_candidate_vindex_fill h_out seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,runSchedule_singleton,Invocation.run,FP.Structural.exec,source] using original_trace_run M 256 seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,runSchedule_singleton,Invocation.run,FP.Structural.exec,source] using candidate_trace_run M 256 seed right
  · intro o j _
    have ho : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s5.mem "out" (TileShape.linearIndex [256] j)) =
      mapCell id (right.s3.mem "out" (TileShape.linearIndex [256] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (same_output M 256 (by decide) seed constants left right j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have o0 := outside_of_lanes (n := 32) q "vcat" offset fun k => by
      have h : q≠"vcat" ∨ offset≠TileShape.linearIndex [32] (k,PUnit.unit) := outside.2 (0 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 64) q "vcat_1" offset fun k => by
      have h : q≠"vcat_1" ∨ offset≠TileShape.linearIndex [64] (k,PUnit.unit) := outside.2 (1 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o2 := outside_of_lanes (n := 64) q "vcat_2" offset fun k => by
      have h : q≠"vcat_2" ∨ offset≠TileShape.linearIndex [64] (k,PUnit.unit) := outside.2 (2 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o3 := outside_of_lanes (n := 96) q "vcat_3" offset fun k => by
      have h : q≠"vcat_3" ∨ offset≠TileShape.linearIndex [96] (k,PUnit.unit) := outside.2 (3 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o4 := outside_of_lanes (n := 256) q "vcat_4" offset fun k => by
      have h : q≠"vcat_4" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (4 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o5 := outside_of_lanes (n := 256) q "out" offset fun k => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.1 (0 : Fin 1) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    exact (original_trace_frame M 256 seed left q offset o0 o1 o2 o3 o4 o5).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have o0 := outside_of_lanes (n := 4) q "candidate_vsub" offset fun k => by
      have h : q≠"candidate_vsub" ∨ offset≠TileShape.linearIndex [4] (k,PUnit.unit) := outside.2 (5 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 4) q "candidate_vremainder" offset fun k => by
      have h : q≠"candidate_vremainder" ∨ offset≠TileShape.linearIndex [4] (k,PUnit.unit) := outside.2 (6 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o2 := outside_of_lanes (n := 256) q "candidate_vindex_fill" offset fun k => by
      have h : q≠"candidate_vindex_fill" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.2 (7 : Fin 8) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o3 := outside_of_lanes (n := 256) q "out" offset fun k => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [256] (k,PUnit.unit) := outside.1 (0 : Fin 1) (k,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    exact (candidate_trace_frame M 256 seed right q offset o0 o1 o2 o3).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)

#axiomsClean same_output
#axiomsClean original_trace_safe
#axiomsClean candidate_trace_safe
#axiomsClean equivalent
#print_fp_assumptions equivalent
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_fwd.SourceGraph

import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.Run
import bench.bug_detection.tasks.moe_topk_renorm_skipped.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.MoETopKRenorm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 one16 one32 zero16 zero32)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.IO.FP.admissible α

def vals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))))))
  · exact fun i=>value16 (xWord i.1.val)
  · exact fun _=>value32 (zero32)
  · exact fun i=>value16 (singleWord tiny16 i.1.val)
  · exact fun i=>value16 (singleWord big16 i.1.val)
  · exact fun i=>value16 (singleWord two16 i.1.val)
  · exact fun _=>value16 (zero16)
  · exact fun _=>value16 (zero16)
  · exact fun _=>value16 (zero16)

def witnessState : State Carrier where
  mem := fun r i=>
    if r="router" then Cell.mk .real (value32 zero32)
    else if r="x" then Cell.mk .bf16 (value16 (xWord i))
    else if r="gate" then Cell.mk .bf16 (value16 (singleWord tiny16 i))
    else if r="up" then Cell.mk .bf16 (value16 (singleWord big16 i))
    else if r="down" then Cell.mk .bf16 (value16 (singleWord two16 i))
    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def bounds (r : RegionName) : Nat :=
  if r∈(interface Carrier).buffers then
    if r="x" ∨ r="out" then 32768
    else if r="router" then 262144
    else if r="gate" ∨ r="up" ∨ r="down" then 167772160
    else if r="shared_gate" ∨ r="shared_up" ∨ r="shared_down" then 1048576
    else 96
  else 0

theorem bound_x : bounds "x"=32768 := by decide +kernel
theorem bound_router : bounds "router"=262144 := by decide +kernel
theorem bound_gate : bounds "gate"=167772160 := by decide +kernel
theorem bound_up : bounds "up"=167772160 := by decide +kernel
theorem bound_down : bounds "down"=167772160 := by decide +kernel
theorem bound_shared_gate : bounds "shared_gate"=1048576 := by decide +kernel
theorem bound_shared_up : bounds "shared_up"=1048576 := by decide +kernel
theorem bound_shared_down : bounds "shared_down"=1048576 := by decide +kernel
theorem bound_route_index : bounds "route_index"=96 := by decide +kernel
theorem bound_route_score : bounds "route_score"=96 := by decide +kernel
theorem bound_route_prob : bounds "route_prob"=96 := by decide +kernel
theorem bound_out : bounds "out"=32768 := by decide +kernel

theorem bounded : (interface Carrier).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    exact if_neg outside
  · intro i j _
    fin_cases i
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "x"
      simpa only [bound_x,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "router"
      simpa only [bound_router,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [167772160] at j
      change TileShape.linearIndex [167772160] j<bounds "gate"
      simpa only [bound_gate,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [167772160] at j
      change TileShape.linearIndex [167772160] j<bounds "up"
      simpa only [bound_up,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [167772160] at j
      change TileShape.linearIndex [167772160] j<bounds "down"
      simpa only [bound_down,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "shared_gate"
      simpa only [bound_shared_gate,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "shared_up"
      simpa only [bound_shared_up,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "shared_down"
      simpa only [bound_shared_down,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro o j _
    have index : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j<bounds "out"
    simpa only [bound_out,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro k j _
    fin_cases k
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "route_index"
      simpa only [bound_route_index,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "route_score"
      simpa only [bound_route_score,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "route_prob"
      simpa only [bound_route_prob,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem witness_typed : (interface Carrier).InputCells vals witnessState := by
  intro i j _
  fin_cases i
  · change witnessState.mem "x" (TileShape.linearIndex [32768] j)=
      Cell.mk .bf16 (value16 (xWord j.1.val))
    rw [show TileShape.linearIndex [32768] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "router" (TileShape.linearIndex [262144] j)=
      Cell.mk .real (value32 (zero32))
    rw [show TileShape.linearIndex [262144] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "gate" (TileShape.linearIndex [167772160] j)=
      Cell.mk .bf16 (value16 (singleWord tiny16 j.1.val))
    rw [show TileShape.linearIndex [167772160] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "up" (TileShape.linearIndex [167772160] j)=
      Cell.mk .bf16 (value16 (singleWord big16 j.1.val))
    rw [show TileShape.linearIndex [167772160] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "down" (TileShape.linearIndex [167772160] j)=
      Cell.mk .bf16 (value16 (singleWord two16 j.1.val))
    rw [show TileShape.linearIndex [167772160] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "shared_gate" (TileShape.linearIndex [1048576] j)=
      Cell.mk .bf16 (value16 (zero16))
    rw [show TileShape.linearIndex [1048576] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "shared_up" (TileShape.linearIndex [1048576] j)=
      Cell.mk .bf16 (value16 (zero16))
    rw [show TileShape.linearIndex [1048576] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "shared_down" (TileShape.linearIndex [1048576] j)=
      Cell.mk .bf16 (value16 (zero16))
    rw [show TileShape.linearIndex [1048576] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl

def job (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier :=
  {kernel:=source candidate,backend:=profile rest,pids:=fun _=>0}

theorem witness_sample (invocation : Invocation Carrier) : SampleMemory (invocation.initial witnessState).mem := by
  constructor <;> intro i <;> rw [Invocation.initial_mem] <;> rfl

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun v=>admissible v ∧ True) domain where
  jobs := [job rest candidate]
  outputPrecision := [.bf16]


theorem executions (rest : Algebra Carrier) :
    ScheduleSafe bounds [job rest Bool.false] witnessState ∧
    ScheduleSafe bounds [job rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [job rest Bool.false] witnessState=some left ∧
      runSchedule [job rest Bool.true] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (weight16 Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (weight16 Bool.true)) := by
  let seed := (job rest Bool.false).initial witnessState
  have inputs := witness_sample (job rest Bool.false)
  have accesses : Bounds bounds := ⟨le_of_eq bound_x.symm, le_of_eq bound_router.symm, le_of_eq bound_gate.symm, le_of_eq bound_up.symm, le_of_eq bound_down.symm, le_of_eq bound_shared_gate.symm, le_of_eq bound_shared_up.symm, le_of_eq bound_shared_down.symm, le_of_eq bound_out.symm, le_of_eq bound_route_index.symm, le_of_eq bound_route_score.symm, le_of_eq bound_route_prob.symm⟩
  obtain ⟨left,oldRun,oldSafe,oldWord⟩ := run_source rest Bool.false bounds accesses seed inputs
  obtain ⟨right,newRun,newSafe,newWord⟩ := run_source rest Bool.true bounds accesses seed inputs
  refine ⟨?_,?_,left,right,?_,?_,oldWord,newWord⟩
  · rw [scheduleSafe_singleton]; exact oldSafe
  · rw [scheduleSafe_singleton]; exact newSafe
  · rw [runSchedule_singleton]; exact oldRun
  · rw [runSchedule_singleton]; exact newRun

theorem different_words : Cell.mk .bf16 (value16 (weight16 Bool.false))≠Cell.mk .bf16 (value16 (weight16 Bool.true)) := by
  intro h
  have bits := congrArg (fun c : Cell Carrier=>(c.read .bf16).1.bits.toNat) h
  change (weight16 Bool.false).bits.toNat = (weight16 Bool.true).bits.toNat at bits
  rw [original_weight, candidate_weight] at bits
  exact (by decide +kernel : (0x3ef1:Nat)≠0x3fb5) bits

refutation inequivalent (rest : Algebra Carrier)
    (domain : FP.Guarded.Domain Carrier) (rules : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false domain ≡[rules] pipeline rest Bool.true domain := by
  intro proof
  obtain ⟨_,_,left,right,oldRun,newRun,oldWord,newWord⟩ := executions rest
  have observed := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false domain) (pipeline rest Bool.true domain)
    rules proof vals ⟨trivial,trivial⟩ bounds bounded witnessState witness_typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,oldRun,newRun,Option.map_some] at observed
  have lane := congrFun (congrFun (Option.some.inj observed) (0 : Fin 1)) ((0 : Fin 32768),PUnit.unit)
  simp only [interface,VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.IO.FP.io,
    VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.IO.core,if_pos trivial,
    TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  have equal := Option.some.inj lane
  rw [oldWord,newWord] at equal
  simp only [mapCell,mapValue,id_eq] at equal
  exact different_words equal

#axiomsClean executions
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.MoETopKRenorm

import bench.bug_detection.tasks.attn_qknorm_wrong_dim.Proofs.FP.Run
import bench.bug_detection.tasks.attn_qknorm_wrong_dim.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.QKNormDimension
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 one16 one32 zero16)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.BugDetection.attn_qknorm_wrong_dim.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.BugDetection.attn_qknorm_wrong_dim.IO.FP.admissible α

def vals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))))
  · exact fun i=>value16 (queryWord i.1.val)
  · exact fun _=>value16 zero16
  · exact fun _=>value16 one16
  · exact fun _=>value32 one32
  · exact fun _=>value32 one32

def witnessState : State Carrier where
  mem := fun q off=>
    if q="q" then Cell.mk .bf16 (value16 (queryWord off))
    else if q="v" then Cell.mk .bf16 (value16 one16)
    else if q="qw" ∨ q="kw" then Cell.mk .real (value32 one32)
    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def bounds (q : RegionName) : Nat :=
  if q∈(interface Carrier).buffers then (if q="qw" ∨ q="kw" then 128 else 32768) else 0

theorem bound_q : bounds "q"=32768 := by decide +kernel
theorem bound_k : bounds "k"=32768 := by decide +kernel
theorem bound_v : bounds "v"=32768 := by decide +kernel
theorem bound_qw : bounds "qw"=128 := by decide +kernel
theorem bound_kw : bounds "kw"=128 := by decide +kernel
theorem bound_y : bounds "out"=32768 := by decide +kernel

theorem bounded : (interface Carrier).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    exact if_neg outside
  · intro i j _
    fin_cases i
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "q"
      simpa only [bound_q,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "k"
      simpa only [bound_k,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "v"
      simpa only [bound_v,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "qw"
      simpa only [bound_qw,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "kw"
      simpa only [bound_kw,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro o j _
    have index : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j<bounds "out"
    simpa only [bound_y,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro k
    exact Fin.elim0 k

theorem witness_typed : (interface Carrier).InputCells vals witnessState := by
  intro i j _
  fin_cases i
  · change witnessState.mem "q" (TileShape.linearIndex [32768] j)=Cell.mk .bf16 (value16 (queryWord j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,witnessState,if_pos rfl,if_true]
  · rfl
  · rfl
  · rfl
  · rfl

def job (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier :=
  {kernel:=source candidate 16 16 128,backend:=profile rest,pids:=fun _=>0}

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
      left.mem "out" 0=expected Bool.false ∧
      right.mem "out" 0=expected Bool.true := by
  let seed := (job rest Bool.false).initial witnessState
  have inputs := witness_sample (job rest Bool.false)
  have accesses : Bounds bounds := ⟨le_of_eq bound_q.symm,le_of_eq bound_k.symm,le_of_eq bound_v.symm,
    le_of_eq bound_qw.symm,le_of_eq bound_kw.symm,le_of_eq bound_y.symm⟩
  obtain ⟨left,oldRun,oldSafe,oldWord⟩ := run_source rest Bool.false bounds accesses seed inputs
  obtain ⟨right,newRun,newSafe,newWord⟩ := run_source rest Bool.true bounds accesses seed inputs
  refine ⟨?_,?_,left,right,?_,?_,oldWord,newWord⟩
  · rw [scheduleSafe_singleton]; exact oldSafe
  · rw [scheduleSafe_singleton]; exact newSafe
  · rw [runSchedule_singleton]; exact oldRun
  · rw [runSchedule_singleton]; exact newRun

theorem different_words : expected Bool.false≠expected Bool.true := by
  intro h
  have bits := congrArg (fun c : Cell Carrier=>(c.read .bf16).1.bits.toNat) h
  exact (by decide +kernel : (0x3f80:Nat)≠0x7fc0) bits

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
  simp only [interface,VeriTile.Bench.BugDetection.attn_qknorm_wrong_dim.IO.FP.io,
    VeriTile.Bench.BugDetection.attn_qknorm_wrong_dim.IO.core,if_pos trivial,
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
end VeriTile.Triton.FP.QKNormDimension

import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.CandidateLoop
import bench.bug_detection.tasks.ben_layernorm_welford.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 one32 zero32)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.BugDetection.ben_layernorm_welford.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.BugDetection.ben_layernorm_welford.IO.FP.admissible α

def vals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun _=>value16 large16
  · exact fun _=>value32 one32
  · exact fun _=>value32 zero32

def witnessState : State Carrier where
  mem := fun q _=>
    if q="x" then Cell.mk .bf16 (value16 large16)
    else if q="weight" then Cell.mk .real (value32 one32)
    else Cell.mk .real (value32 zero32)
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def bounds (q : RegionName) : Nat :=
  if q∈(interface Carrier).buffers then 32768 else 0

theorem bound_x : bounds "x"=32768 := by decide +kernel
theorem bound_w : bounds "weight"=32768 := by decide +kernel
theorem bound_b : bounds "bias"=32768 := by decide +kernel
theorem bound_y : bounds "out"=32768 := by decide +kernel

theorem bounded : (interface Carrier).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    exact if_neg outside
  · intro i j _
    fin_cases i
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "x"
      simpa only [bound_x,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "weight"
      have h : j.1.val<32768 := j.1.isLt.trans_le (by decide)
      simpa only [bound_w,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "bias"
      have h : j.1.val<32768 := j.1.isLt.trans_le (by decide)
      simpa only [bound_b,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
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
  fin_cases i <;> rfl

def source (candidate : Bool) :=
  if candidate then candidateRows 16 else originalRows 16

def job (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier :=
  {kernel:=source candidate,backend:=model rest,pids:=fun _=>0}

theorem witness_sample (invocation : Invocation Carrier) : SampleMemory (invocation.initial witnessState) := by
  constructor <;> intro i <;> rw [Invocation.initial_mem] <;> rfl

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun v=>admissible v ∧ True) domain where
  jobs := [job rest candidate]
  outputPrecision := [.bf16]

theorem original_result_of_run (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (sample : SampleMemory s) :
    ∃ t, run (model rest) (originalRows rows).surfaceBody s=some t ∧
      ∀ off<rows*2048, t.mem "out" off=Cell.mk .bf16 (value16 nanOutput) :=
  Exists.intro (originalExecution (model rest) rows s).val
    (And.intro (originalExecution (model rest) rows s).property (original_output rest rows s sample))

theorem executions (rest : Algebra Carrier) :
    ScheduleSafe bounds [job rest Bool.false] witnessState ∧
    ScheduleSafe bounds [job rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [job rest Bool.false] witnessState=some left ∧
      runSchedule [job rest Bool.true] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 nanOutput) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 positiveOutput) := by
  let seed := (job rest Bool.false).initial witnessState
  have inputs : SampleMemory seed := witness_sample (job rest Bool.false)
  have bx : 16*2048≤bounds "x" := by rw [bound_x]
  have bw : 2048≤bounds "weight" := bound_w ▸ (by decide)
  have bb : 2048≤bounds "bias" := bound_b ▸ (by decide)
  have bys : 16*2048≤bounds "out" := by rw [bound_y]
  obtain ⟨first, ranFirst, originalWords⟩ := original_result_of_run rest 16 seed inputs
  obtain ⟨second, ranSecond, safeSecond, words⟩ :=
    candidate_run rest 16 bounds bx bw bb bys seed inputs
  refine ⟨?_,?_,first,second,?_,?_,originalWords 0 (by decide),words 0 (by decide)⟩
  · rw [scheduleSafe_singleton]
    exact original_safe (model rest) 16 bounds bx bw bb bys seed
  · rw [scheduleSafe_singleton]
    exact safeSecond
  · rw [runSchedule_singleton]
    exact ranFirst
  · rw [runSchedule_singleton]
    exact ranSecond

theorem different_words :
    Cell.mk .bf16 (value16 nanOutput)≠(Cell.mk .bf16 (value16 positiveOutput) : Cell Carrier) := by
  intro same
  have bits := congrArg (fun c : Cell Carrier=>(c.read .bf16).1.bits.toNat) same
  exact (by decide +kernel : nanOutput.bits.toNat≠positiveOutput.bits.toNat) bits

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
  simp only [interface,VeriTile.Bench.BugDetection.ben_layernorm_welford.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_layernorm_welford.IO.core,if_pos trivial,
    TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  have equal := Option.some.inj lane
  rw [oldWord,newWord] at equal
  simp only [mapCell,mapValue,id_eq] at equal
  exact different_words equal

#axiomsClean bounded
#axiomsClean witness_typed
#axiomsClean executions
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.LayerNormWelford

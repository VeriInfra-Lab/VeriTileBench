import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Run
import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 one16 zero16)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
open VeriTile.Triton.FP.MoETopKRenorm (singleWord read_word)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.BugDetection.mlp_gelu_exact_vs_tanh.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.BugDetection.mlp_gelu_exact_vs_tanh.IO.FP.admissible α
set_option linter.unnecessarySeqFocus false

def vals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))
  · exact fun i=>value16 (xWord i.1.val)
  · exact fun i=>value16 (singleWord gateWord i.1.val)
  · exact fun i=>value16 (singleWord one16 i.1.val)
  · exact fun i=>value16 (singleWord one16 i.1.val)

def witnessState : State Carrier where
  mem := fun r i=>
    if r="x" then Cell.mk .bf16 (value16 (xWord i))
    else if r="gate" then Cell.mk .bf16 (value16 (singleWord gateWord i))
    else if r="up" then Cell.mk .bf16 (value16 (singleWord one16 i))
    else if r="down" then Cell.mk .bf16 (value16 (singleWord one16 i))

    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def bounds (r : RegionName) : Nat :=
  if r∈(interface Carrier).buffers then
    if r="x" ∨ r="out" then 32768 else 2097152
  else 0

theorem bound_x : bounds "x"=32768 := by decide +kernel
theorem bound_gate : bounds "gate"=2097152 := by decide +kernel
theorem bound_up : bounds "up"=2097152 := by decide +kernel
theorem bound_down : bounds "down"=2097152 := by decide +kernel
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
    · change TileIndex [2097152] at j
      change TileShape.linearIndex [2097152] j<bounds "gate"
      simpa only [bound_gate,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2097152] at j
      change TileShape.linearIndex [2097152] j<bounds "up"
      simpa only [bound_up,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2097152] at j
      change TileShape.linearIndex [2097152] j<bounds "down"
      simpa only [bound_down,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

  · intro o j _
    have index : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j<bounds "out"
    simpa only [bound_out,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro k
    exact Fin.elim0 k

theorem witness_typed : (interface Carrier).InputCells vals witnessState := by
  intro i j _
  fin_cases i
  · change witnessState.mem "x" (TileShape.linearIndex [32768] j)=
      Cell.mk .bf16 (value16 (xWord j.1.val))
    rw [show TileShape.linearIndex [32768] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "gate" (TileShape.linearIndex [2097152] j)=
      Cell.mk .bf16 (value16 (singleWord gateWord j.1.val))
    rw [show TileShape.linearIndex [2097152] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "up" (TileShape.linearIndex [2097152] j)=
      Cell.mk .bf16 (value16 (singleWord one16 j.1.val))
    rw [show TileShape.linearIndex [2097152] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl
  · change witnessState.mem "down" (TileShape.linearIndex [2097152] j)=
      Cell.mk .bf16 (value16 (singleWord one16 j.1.val))
    rw [show TileShape.linearIndex [2097152] j=j.1.val by simp [TileShape.linearIndex,TileShape.product]]
    rfl

def job (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier where
  kernel := source candidate
  backend := profile rest
  pids := fun _=>0

def pipeline (rest : Algebra Carrier) (candidate : Bool) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun vals=>admissible vals ∧ True) domain where
  jobs := [job rest candidate]
  outputPrecision := [.bf16]

theorem witness_sample (j : Invocation Carrier) : Sample (j.initial witnessState).mem := by
  constructor <;> intro off <;> rw [Invocation.initial_mem] <;> rfl

theorem executions (rest : Algebra Carrier) :
    ScheduleSafe bounds [job rest Bool.false] witnessState ∧
    ScheduleSafe bounds [job rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [job rest Bool.false] witnessState=some left ∧
      runSchedule [job rest Bool.true] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (expected Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (expected Bool.true)) := by
  let seed := (job rest Bool.false).initial witnessState
  have inputs := witness_sample (job rest Bool.false)
  have accesses : Bounds bounds := ⟨le_of_eq bound_x.symm,le_of_eq bound_gate.symm,le_of_eq bound_up.symm,
    le_of_eq bound_down.symm,le_of_eq bound_out.symm⟩
  have old := trace (profile rest) (dot16 rest) (supports rest) Bool.false bounds accesses seed
  have new := trace (profile rest) (dot16 rest) (supports rest) Bool.true bounds accesses seed
  refine ⟨?_,?_,finalState (profile rest) (dot16 rest) Bool.false seed,
    finalState (profile rest) (dot16 rest) Bool.true seed,?_,?_,
    observed rest Bool.false seed inputs,observed rest Bool.true seed inputs⟩
  · rw [scheduleSafe_singleton]
    exact old.2
  · rw [scheduleSafe_singleton]
    exact new.2
  · rw [runSchedule_singleton]
    exact old.1
  · rw [runSchedule_singleton]
    exact new.1

theorem different_words :
    Cell.mk .bf16 (value16 (expected Bool.false))≠Cell.mk .bf16 (value16 (expected Bool.true)) := by
  intro equality
  have words := congrArg (fun c : Cell Carrier=>(c.read .bf16).1) equality
  simp only [read_word] at words
  exact output_words_differ words

refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (rules : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false domain ≡[rules] pipeline rest Bool.true domain := by
  intro proof
  obtain ⟨_,_,left,right,oldRun,newRun,oldWord,newWord⟩ := executions rest
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false domain) (pipeline rest Bool.true domain)
    rules proof vals ⟨trivial,trivial⟩ bounds bounded witnessState witness_typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,oldRun,newRun,Option.map_some] at observation
  let output : Fin (interface Carrier).outputs.length := ⟨0, by decide⟩
  let first : TileIndex (interface Carrier).outputs[output].shape := ((0 : Fin 32768), PUnit.unit)
  have lane := congrFun (congrFun (Option.some.inj observation) output) first
  have mask : (interface Carrier).outputMask output vals first := trivial
  have offset : (interface Carrier).write output vals first = 0 := rfl
  have region : (interface Carrier).outputs[output].buf = "out" := rfl
  simp only [if_pos mask, offset, region] at lane
  have equal := Option.some.inj lane
  rw [oldWord,newWord] at equal
  simp only [mapCell,mapValue,id_eq] at equal
  exact different_words equal

#axiomsClean executions
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.GeluComparison

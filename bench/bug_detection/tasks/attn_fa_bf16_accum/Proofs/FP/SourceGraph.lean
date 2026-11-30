import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Run
import bench.bug_detection.tasks.attn_fa_bf16_accum.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 one32 zero32)
open VeriTile.Triton.FP.OnlineSoftmax (profile)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.BugDetection.attn_fa_bf16_accum.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.BugDetection.attn_fa_bf16_accum.IO.FP.admissible α

def vals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun _=>value16 VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.zero16
  · exact fun _=>value16 VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.zero16
  · exact fun i=>value16 (dataWord (i.1.val/128))

def witnessState : State Carrier where
  mem := fun q off=>
    Cell.mk .bf16 (if q="v" then value16 (dataWord (off/128))
      else value16 VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.zero16)
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def bounds (q : RegionName) : Nat :=
  if q∈(interface Carrier).buffers then (if q="probabilities" then 268435456 else 2097152) else 0

theorem bound_x : bounds "q"=2097152 := by decide +kernel
theorem bound_w : bounds "k"=2097152 := by decide +kernel
theorem bound_b : bounds "v"=2097152 := by decide +kernel
theorem bound_y : bounds "out"=2097152 := by decide +kernel

theorem bound_p : bounds "probabilities"=268435456 := by decide +kernel

theorem bounded : (interface Carrier).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    exact if_neg outside
  · intro i j _
    fin_cases i
    · change TileIndex [2097152] at j
      change TileShape.linearIndex [2097152] j<bounds "q"
      simpa only [bound_x,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2097152] at j
      change TileShape.linearIndex [2097152] j<bounds "k"
      have h : j.1.val<2097152 := j.1.isLt.trans_le (by decide)
      simpa only [bound_w,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    · change TileIndex [2097152] at j
      change TileShape.linearIndex [2097152] j<bounds "v"
      have h : j.1.val<2097152 := j.1.isLt.trans_le (by decide)
      simpa only [bound_b,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · intro o j _
    have index : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [2097152] at j
    change TileShape.linearIndex [2097152] j<bounds "out"
    simpa only [bound_y,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro k j _
    have index : k=(0 : Fin 1) := Fin.eq_zero k
    subst k
    change TileIndex [268435456] at j
    change TileShape.linearIndex [268435456] j<bounds "probabilities"
    simpa only [bound_p,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem witness_typed : (interface Carrier).InputCells vals witnessState := by
  intro i j _
  fin_cases i
  · rfl
  · rfl
  · change witnessState.mem "v" (TileShape.linearIndex [2097152] j)=
      Cell.mk .bf16 (value16 (dataWord (j.1.val/128)))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,witnessState,if_pos rfl,if_true]

def job (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier :=
  {kernel:=source candidate 16384 128,backend:=profile rest,pids:=fun _=>0}

theorem witness_sample (invocation : Invocation Carrier) : SampleMemory (invocation.initial witnessState).mem := by
  constructor <;> intro i <;> rw [Invocation.initial_mem] <;> rfl

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun v=>admissible v ∧ True) domain where
  jobs := [job rest candidate]
  outputPrecision := [.bf16]


def originalWord := Cell.mk .bf16 (value16 (FP.Value.ofBits .bf16 0x3e2d))
def candidateWord := Cell.mk .bf16 (value16 roundedOutput)

theorem executions (rest : Algebra Carrier) :
    ScheduleSafe bounds [job rest Bool.false] witnessState ∧
    ScheduleSafe bounds [job rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [job rest Bool.false] witnessState=some left ∧
      runSchedule [job rest Bool.true] witnessState=some right ∧
      left.mem "out" outputOffset=originalWord ∧
      right.mem "out" outputOffset=candidateWord := by
  let seed := (job rest Bool.false).initial witnessState
  have inputs := witness_sample (job rest Bool.false)
  have bq : 2097152≤bounds "q" := by rw [bound_x]
  have bk : 2097152≤bounds "k" := by rw [bound_w]
  have bv : 2097152≤bounds "v" := by rw [bound_b]
  have bys : 2097152≤bounds "out" := by rw [bound_y]
  have bp : 268435456≤bounds "probabilities" := by rw [bound_p]
  obtain ⟨left,oldRun,oldSafe,oldWord⟩ := run_source rest Bool.false 16381 bounds bq bk bv bys bp seed inputs
  obtain ⟨right,newRun,newSafe,newWord⟩ := run_source rest Bool.true 16381 bounds bq bk bv bys bp seed inputs
  refine ⟨?_,?_,left,right,?_,?_,oldWord,newWord⟩
  · rw [scheduleSafe_singleton]; exact oldSafe
  · rw [scheduleSafe_singleton]; exact newSafe
  · rw [runSchedule_singleton]; exact oldRun
  · rw [runSchedule_singleton]; exact newRun

theorem different_words : originalWord≠candidateWord := by
  intro h
  have bits := congrArg (fun c : Cell Carrier=>(c.read .bf16).1.bits.toNat) h
  exact (by decide +kernel : (0x3e2d:Nat)≠0x3e2e) bits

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
  have lane := congrFun (congrFun (Option.some.inj observed) (0 : Fin 1)) ((256 : Fin 2097152),PUnit.unit)
  simp only [interface,VeriTile.Bench.BugDetection.attn_fa_bf16_accum.IO.FP.io,
    VeriTile.Bench.BugDetection.attn_fa_bf16_accum.IO.core,if_pos trivial,
    TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" outputOffset))=some (mapCell id (right.mem "out" outputOffset)) at lane
  have equal := Option.some.inj lane
  rw [oldWord,newWord] at equal
  simp only [mapCell,mapValue,id_eq] at equal
  exact different_words equal

#axiomsClean executions
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.AttentionBF16Accum

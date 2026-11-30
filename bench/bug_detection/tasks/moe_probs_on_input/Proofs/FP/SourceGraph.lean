import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Run
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.SourceGraph
import bench.bug_detection.tasks.moe_probs_on_input.IO

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.moe_probs_on_input
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
open VeriTile.Triton.FP.MoETopKRenorm (vals bounds bounded witness_typed witnessState Bounds
  bound_x bound_router bound_gate bound_up bound_down bound_shared_gate bound_shared_up bound_shared_down
  bound_out bound_route_index bound_route_score bound_route_prob witness_sample read_word)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

theorem typed_io_matches :
    IO.FP.io Carrier=MoETopKRenorm.interface Carrier := rfl

def invocation (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier where
  kernel := if candidate then Kernels.candidate else Kernels.original
  backend := profile rest
  pids := fun _=>0

def pipeline (rest : Algebra Carrier) (candidate : Bool) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (IO.FP.io Carrier) (fun vals=>IO.FP.admissible vals ∧ True) domain where
  jobs := [invocation rest candidate]
  outputPrecision := [.bf16]

theorem executions (rest : Algebra Carrier) :
    ScheduleSafe bounds [invocation rest Bool.false] witnessState ∧
    ScheduleSafe bounds [invocation rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [invocation rest Bool.false] witnessState=some left ∧
      runSchedule [invocation rest Bool.true] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 selectedWeight) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 candidateWord) := by
  have first : invocation rest Bool.false=MoETopKRenorm.job (extra rest) Bool.false := by
    unfold invocation
    rw [if_neg (by decide : Bool.false≠Bool.true),reference_source]
    rfl
  obtain ⟨oldSafe,_,left,_,oldRun,_,oldWord,_⟩ := MoETopKRenorm.executions (extra rest)
  let seed := (invocation rest Bool.true).initial witnessState
  have inputs := witness_sample (invocation rest Bool.true)
  have safeBounds : Bounds bounds :=
    ⟨le_of_eq bound_x.symm,le_of_eq bound_router.symm,le_of_eq bound_gate.symm,le_of_eq bound_up.symm,
      le_of_eq bound_down.symm,le_of_eq bound_shared_gate.symm,le_of_eq bound_shared_up.symm,
      le_of_eq bound_shared_down.symm,le_of_eq bound_out.symm,le_of_eq bound_route_index.symm,
      le_of_eq bound_route_score.symm,le_of_eq bound_route_prob.symm⟩
  obtain ⟨right,newRun,newSafe,newWord⟩ := candidate_run rest bounds safeBounds seed inputs
  refine ⟨?_,?_,left,right,?_,?_,oldWord,newWord⟩
  · rw [first]
    exact oldSafe
  · rw [scheduleSafe_singleton]
    exact newSafe
  · rw [first]
    exact oldRun
  · rw [runSchedule_singleton]
    exact newRun

theorem different_words :
    Cell.mk .bf16 (value16 selectedWeight)≠Cell.mk .bf16 (value16 candidateWord) := by
  intro equal
  have bits := congrArg (fun c : Cell Carrier=>(c.read .bf16).1) equal
  simp only [read_word] at bits
  exact different bits

refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (rules : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false domain ≡[rules] pipeline rest Bool.true domain := by
  intro proof
  obtain ⟨_,_,left,right,oldRun,newRun,oldWord,newWord⟩ := executions rest
  have observed := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false domain) (pipeline rest Bool.true domain)
    rules proof vals ⟨trivial,trivial⟩ bounds bounded witnessState witness_typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,oldRun,newRun,Option.map_some] at observed
  have lane := congrFun (congrFun (Option.some.inj observed) (0 : Fin 1)) ((0 : Fin 32768),PUnit.unit)
  simp only [IO.FP.io,IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  have equal := Option.some.inj lane
  rw [oldWord,newWord] at equal
  simp only [mapCell,mapValue,id_eq] at equal
  exact different_words equal

#axiomsClean executions
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput

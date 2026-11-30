import bench.bug_detection.tasks.moe_capacity_drop.Proofs.FP.Run
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.SourceGraph
import bench.bug_detection.tasks.moe_capacity_drop.IO

namespace VeriTile.Triton.FP.MoECapacityDrop
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.moe_capacity_drop
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16)
open VeriTile.Triton.FP.MoETopKRenorm (vals bounds bounded witness_typed witnessState Bounds
  bound_x bound_router bound_gate bound_up bound_down bound_shared_gate bound_shared_up bound_shared_down
  bound_out bound_route_index bound_route_score bound_route_prob witness_sample read_word profile weight16)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

theorem typed_io_matches :
    IO.FP.io Carrier=MoETopKRenorm.interface Carrier := rfl

def invocation (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier where
  kernel := source candidate
  backend := profile rest
  pids := fun _=>0

def pipeline (rest : Algebra Carrier) (candidate : Bool) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (IO.FP.io Carrier) (fun vals=>IO.FP.admissible vals ∧ True) domain where
  jobs := [invocation rest candidate]
  outputPrecision := [.bf16]

theorem witness_runs (rest : Algebra Carrier) :
    ScheduleSafe bounds [invocation rest Bool.false] witnessState ∧
    ScheduleSafe bounds [invocation rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [invocation rest Bool.false] witnessState=some left ∧
      runSchedule [invocation rest Bool.true] witnessState=some right ∧
      left.mem "out" 2048=Cell.mk .bf16 (value16 (weight16 Bool.false)) ∧
      right.mem "out" 2048=Cell.mk .bf16 (value16 zero16) := by
  have safeBounds : Bounds bounds :=
    ⟨le_of_eq bound_x.symm,le_of_eq bound_router.symm,le_of_eq bound_gate.symm,le_of_eq bound_up.symm,
      le_of_eq bound_down.symm,le_of_eq bound_shared_gate.symm,le_of_eq bound_shared_up.symm,
      le_of_eq bound_shared_down.symm,le_of_eq bound_out.symm,le_of_eq bound_route_index.symm,
      le_of_eq bound_route_score.symm,le_of_eq bound_route_prob.symm⟩
  obtain ⟨left,oldRun,oldSafe,oldWords⟩ := executions rest bounds safeBounds Bool.false
    ((invocation rest Bool.false).initial witnessState) (witness_sample (invocation rest Bool.false))
  obtain ⟨right,newRun,newSafe,newWords⟩ := executions rest bounds safeBounds Bool.true
    ((invocation rest Bool.true).initial witnessState) (witness_sample (invocation rest Bool.true))
  refine ⟨?_,?_,left,right,?_,?_,?_,?_⟩
  · rw [scheduleSafe_singleton]
    exact oldSafe
  · rw [scheduleSafe_singleton]
    exact newSafe
  · rw [runSchedule_singleton]
    exact oldRun
  · rw [runSchedule_singleton]
    exact newRun
  · exact oldWords (1 : Fin 16)
  · exact newWords (1 : Fin 16)

theorem different_words :
    Cell.mk .bf16 (value16 (weight16 Bool.false))≠Cell.mk .bf16 (value16 zero16) := by
  intro equal
  have bits := congrArg (fun c : Cell Carrier=>(c.read .bf16).1) equal
  simp only [read_word] at bits
  exact (by decide +kernel : weight16 Bool.false ≠ zero16) bits

refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (rules : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false domain ≡[rules] pipeline rest Bool.true domain := by
  intro proof
  obtain ⟨_,_,left,right,oldRun,newRun,oldWord,newWord⟩ := witness_runs rest
  have observed := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false domain) (pipeline rest Bool.true domain)
    rules proof vals ⟨trivial,trivial⟩ bounds bounded witnessState witness_typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,oldRun,newRun,Option.map_some] at observed
  have lane := congrFun (congrFun (Option.some.inj observed) (0 : Fin 1)) ((2048 : Fin 32768),PUnit.unit)
  simp only [IO.FP.io,IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 2048))=some (mapCell id (right.mem "out" 2048)) at lane
  have equal := Option.some.inj lane
  rw [oldWord,newWord] at equal
  simp only [mapCell,mapValue,id_eq] at equal
  exact different_words equal

#axiomsClean witness_runs
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.MoECapacityDrop

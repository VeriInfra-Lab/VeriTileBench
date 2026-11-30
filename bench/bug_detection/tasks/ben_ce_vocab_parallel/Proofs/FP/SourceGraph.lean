import bench.bug_detection.tasks.ben_ce_vocab_parallel.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
namespace VeriTile.Triton.FP.VocabParallel
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals=>admissible vals ∧ allowed vals) domain where
  jobs := [{kernel:=fixedSource candidate,backend:=model rest,pids:=fun _=>0}]
  outputPrecision := [.bf16]

refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _=>True) domain ≡[R] pipeline rest Bool.true (fun _=>True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false (fun _=>True) domain) (pipeline rest Bool.true (fun _=>True) domain)
    R equivalent witnessVals ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (0 : Fin 1)) ((0 : Fin 64),PUnit.unit)
  simp only [io,VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.core,if_pos trivial,
    TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.VocabParallel

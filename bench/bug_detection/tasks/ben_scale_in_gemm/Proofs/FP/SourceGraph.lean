import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 4300000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (interface Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun vals=>admitted vals ∧ allowed vals) domain where
  jobs := [{kernel:=actualSource 14 candidate,backend:=model rest,pids:=fun _=>0}]
  outputPrecision := [.bf16]

refutation inequivalent (rest : Algebra Carrier) 
    (domain : FP.Guarded.Domain Carrier) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _=>True) domain ≡[R] pipeline rest Bool.true (fun _=>True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := executions_differ rest 14
  have observations := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false (fun _=>True) domain) (pipeline rest Bool.true (fun _=>True) domain)
    R equivalent vals ⟨trivial,trivial⟩ bounds bounded (witnessState 16) seed_matches
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,leftRun,rightRun,Option.map_some] at observations
  have lane := congrFun (congrFun (Option.some.inj observations) (0 : Fin 1))
    ((2048 : Fin 32768),PUnit.unit)
  simp only [interface,VeriTile.Bench.BugDetection.ben_scale_in_gemm.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_scale_in_gemm.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 2048))=some (mapCell id (right.mem "out" 2048)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact words_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Triton.FP.ScaleInGemm

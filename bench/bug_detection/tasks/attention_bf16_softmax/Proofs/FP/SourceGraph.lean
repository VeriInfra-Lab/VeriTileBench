import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.FiniteMaskAttention (io admissible bounds)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 4300000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

def pipeline (rest : Algebra Carrier) (n : Nat) (candidate : Bool)
    (allowed : (io (n+2) Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io (n+2) Carrier) (fun vals=>admissible (n+2) vals ∧ allowed vals) domain where
  jobs := [{kernel:=actualSource n candidate,backend:=model rest,pids:=fun _=>0}]
  outputPrecision := [.bf16]

refutation inequivalent (rest : Algebra Carrier) (n : Nat)
    (domain : FP.Guarded.Domain Carrier) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest n Bool.false (fun _=>True) domain ≡[R] pipeline rest n Bool.true (fun _=>True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := executions_differ rest n
  have observations := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest n Bool.false (fun _=>True) domain) (pipeline rest n Bool.true (fun _=>True) domain)
    R equivalent (vals (n+2)) ⟨trivial,trivial⟩ (bounds (n+2)) (bounded (n+2))
    (witnessState (n+2)) (seed_matches (n+2))
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,leftRun,rightRun,Option.map_some] at observations
  have offset : 2048 < (n+2)*16*128 := by omega
  have lane := congrFun (congrFun (Option.some.inj observations) (0 : Fin 1))
    ((⟨2048,offset⟩ : Fin ((n+2)*16*128)),PUnit.unit)
  simp only [io,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 2048))=some (mapCell id (right.mem "out" 2048)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact words_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Triton.FP.BF16AttentionSoftmax

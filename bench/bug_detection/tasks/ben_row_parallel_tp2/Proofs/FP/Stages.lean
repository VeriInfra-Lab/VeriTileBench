import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.GenericStages

namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph

open VeriTile Triton FP.Structural

noncomputable section

abbrev Carrier := Generic.Carrier
abbrev model := Generic.model

def originalSource (rows cols : Nat) : ComputeKernel :=
  Generic.originalSource rows cols 2048

def candidateSource (rows cols : Nat) : ComputeKernel :=
  Generic.candidateSource rows cols 1024

abbrev originalExecution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :=
  Generic.originalExecution rest rows cols 2048 initial

abbrev candidateExecution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :=
  Generic.candidateExecution rest rows cols 1024 initial

end

end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph

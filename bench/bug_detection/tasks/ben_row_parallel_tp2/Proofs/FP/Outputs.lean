import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.GenericOutputs
namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def aValues (mem : RegionName → Nat → Cell Carrier) (rows width start : Nat) : Values Carrier .bf16 [rows,width] :=
  Generic.aValues mem rows 2048 width start
def bValues (mem : RegionName → Nat → Cell Carrier) (cols width start : Nat) : Values Carrier .bf16 [width,cols] :=
  Generic.bValues mem cols 2048 width start
def dotValues (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (rows cols width start : Nat) :=
  Generic.dotValues rest mem rows cols 2048 width start

def partialMem (rest : Algebra Carrier) (initial : State Carrier) (rows cols : Nat) : RegionName → Nat → Cell Carrier :=
  Generic.partialMem rest initial rows cols 1024

/-- The fixed launch instantiates the symbolic execution at width 2048. -/
theorem original_executions_same (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    (originalExecution rest rows cols initial).val=(Generic.originalExecution rest rows cols 2048 initial).val :=
  rfl

theorem candidate_executions_same (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    (candidateExecution rest rows cols initial).val=(Generic.candidateExecution rest rows cols 1024 initial).val :=
  rfl

theorem original_at_zero (rest : Algebra Carrier) (rows cols : Nat) (positive : 0<rows*cols) (initial : State Carrier) :
    (originalExecution rest rows cols initial).val.mem "out" 0=Cell.mk .bf16
      ((model rest).cast none .fp32 .bf16
        (dotValues rest initial.mem rows cols 2048 0 (FP.DenseTile.matrixIndex rows cols 0 positive))) := by
  rw [original_executions_same]
  exact Generic.original_at_zero rest rows cols 2048 positive initial

theorem candidate_at_zero (rest : Algebra Carrier) (rows cols : Nat) (positive : 0<rows*cols) (initial : State Carrier) :
    (candidateExecution rest rows cols initial).val.mem "out" 0=Cell.mk .bf16
      ((model rest).binary none .bf16 .add
        (Cell.read .bf16 (partialMem rest initial rows cols "partial" 0))
        ((model rest).cast none .fp32 .bf16
          (dotValues rest (partialMem rest initial rows cols) rows cols 1024 1024
            (FP.DenseTile.matrixIndex rows cols 0 positive)))) := by
  rw [candidate_executions_same]
  exact Generic.candidate_at_zero rest rows cols 1024 positive initial

theorem partial_input (rest : Algebra Carrier) (initial : State Carrier) (rows cols : Nat)
    (q : RegionName) (offset : Nat) (different : q≠"partial") :
    partialMem rest initial rows cols q offset=initial.mem q offset :=
  Generic.partial_input rest initial rows cols 1024 q offset different

theorem partial_at_zero (rest : Algebra Carrier) (initial : State Carrier) (rows cols : Nat)
    (positive : 0<rows*cols) :
    partialMem rest initial rows cols "partial" 0=Cell.mk .bf16
      ((model rest).cast none .fp32 .bf16
        (dotValues rest initial.mem rows cols 1024 0 (FP.DenseTile.matrixIndex rows cols 0 positive))) :=
  Generic.partial_at_zero rest initial rows cols 1024 positive


/-- The first shard only writes partial; both complete dot operands still
read exactly the original input and weight memory. -/
theorem partial_dot (rest : Algebra Carrier) (initial : State Carrier)
    (rows cols width start : Nat) :
    dotValues rest (partialMem rest initial rows cols) rows cols width start=
      dotValues rest initial.mem rows cols width start := by
  unfold dotValues Generic.dotValues
  have left : Generic.aValues (partialMem rest initial rows cols) rows 2048 width start=
      Generic.aValues initial.mem rows 2048 width start := by
    funext i
    unfold Generic.aValues
    rw [partial_input rest initial rows cols "x" _ (by decide)]
  have right : Generic.bValues (partialMem rest initial rows cols) cols 2048 width start=
      Generic.bValues initial.mem cols 2048 width start := by
    funext i
    unfold Generic.bValues
    rw [partial_input rest initial rows cols "weight" _ (by decide)]
  rw [left,right]

/-- The original fixed tile's zero lane, without exposing index adapters to
concrete numerical evaluation. -/
theorem original_zero (rest : Algebra Carrier) (initial : State Carrier) :
    (originalExecution rest 16 2048 initial).val.mem "out" 0=Cell.mk .bf16
      ((model rest).cast none .fp32 .bf16
        (dotValues rest initial.mem 16 2048 2048 0 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit))) :=
  original_at_zero rest 16 2048 (by decide) initial

theorem candidate_zero (rest : Algebra Carrier) (initial : State Carrier) :
    (candidateExecution rest 16 2048 initial).val.mem "out" 0=Cell.mk .bf16
      ((model rest).binary none .bf16 .add
        (Cell.read .bf16 (partialMem rest initial 16 2048 "partial" 0))
        ((model rest).cast none .fp32 .bf16
          (dotValues rest (partialMem rest initial 16 2048) 16 2048 1024 1024
            ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)))) :=
  candidate_at_zero rest 16 2048 (by decide) initial

theorem partial_zero (rest : Algebra Carrier) (initial : State Carrier) :
    partialMem rest initial 16 2048 "partial" 0=Cell.mk .bf16
      ((model rest).cast none .fp32 .bf16
        (dotValues rest initial.mem 16 2048 1024 0 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit))) :=
  partial_at_zero rest initial 16 2048 (by decide)
#axiomsClean original_zero
#axiomsClean candidate_zero
#axiomsClean partial_zero
#axiomsClean partial_dot
#axiomsClean original_executions_same
#axiomsClean candidate_executions_same
#axiomsClean partial_input
#axiomsClean partial_at_zero
#axiomsClean original_at_zero
#axiomsClean candidate_at_zero
end
end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph

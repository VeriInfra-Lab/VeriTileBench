import bench.bug_detection.tasks.mlp_tf32_matmul.Proofs.FP.Outputs
import bench.bug_detection.tasks.mlp_tf32_matmul.Proofs.FP.Safety
import bench.bug_detection.tasks.mlp_tf32_matmul.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def io (α : Type) := VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.FP.admissible α
def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource 64 2048 2048 else originalSource 64 2048 2048

def xPayload (offset : Nat) := value32 (xRaw offset)
def wPayload (offset : Nat) := value32 (wRaw offset)
def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))
  · exact fun j=>xPayload j.1.val
  · exact fun j=>wPayload j.1.val

def witnessState : State Carrier where
  mem := fun q offset=>Cell.mk .real
    (if q="x" then xPayload offset else if q="weight" then wPayload offset else value32 (FP.Value.zero .fp32))
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def witnessBounds (q : RegionName) : Nat := if q∈(io Carrier).buffers then 4194304 else 0

theorem original_instance : VeriTile.Bench.BugDetection.mlp_tf32_matmul.Kernels.original=source Bool.false := by rfl
theorem candidate_instance : VeriTile.Bench.BugDetection.mlp_tf32_matmul.Kernels.candidate=source Bool.true := by rfl

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j < witnessBounds "x"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "x"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.FP.io,VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.core]
      rw [bound]
      have hj := j.1.isLt
      omega
    · change TileIndex [4194304] at j
      change TileShape.linearIndex [4194304] j < witnessBounds "weight"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.FP.io,VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.core] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [131072] at j
    change TileShape.linearIndex [131072] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    have bound : witnessBounds "out"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.FP.io,VeriTile.Bench.BugDetection.mlp_tf32_matmul.IO.core]
    rw [bound]
    have hj := j.1.isLt
    omega
  · intro k j active
    fin_cases k

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  · change Cell.mk .real (xPayload (TileShape.linearIndex [131072] j))=Cell.mk .real (xPayload j.1.val)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .real (wPayload (TileShape.linearIndex [4194304] j))=Cell.mk .real (wPayload j.1.val)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem witness_a (k : Fin 2048) :
    aValues witnessState.mem 64 2048 ((0 : Fin 64),k,PUnit.unit)=value32 (xRaw k.val) := by
  simp [aValues,witnessState,xPayload,Cell.read_same]
theorem witness_b (k : Fin 2048) :
    bValues witnessState.mem 2048 2048 (k,(0 : Fin 2048),PUnit.unit)=value32 (wRaw k.val) := by
  simp [bValues,witnessState,wPayload,Cell.read_same]

theorem witness_dot (rounded : Bool) :
    dotValues rounded witnessState.mem 64 2048 2048 ((0 : Fin 64),(0 : Fin 2048),PUnit.unit)=
      value32 (resultWord rounded) := by
  have graph := ordered_words rounded (aValues witnessState.mem 64 2048) (bValues witnessState.mem 2048 2048)
    (0 : Fin 64) (0 : Fin 2048) _ _ witness_a witness_b
  exact graph.trans (congrArg value32 (dot_words rounded 2047))

theorem original_output (rest : Algebra Carrier) :
    (originalExecution rest 64 2048 2048 witnessState).val.mem "out" 0=Cell.mk .real (value32 xWord) := by
  have cast : (model rest).cast none .real .fp32 (value32 (resultWord Bool.false))=value32 xWord := rfl
  have scalar := (congrArg ((model rest).cast none .real .fp32) (witness_dot Bool.false)).trans cast
  exact (original_zero rest witnessState).trans (congrArg (Cell.mk .real) scalar)

theorem candidate_output (rest : Algebra Carrier) :
    (candidateExecution rest 64 2048 2048 witnessState).val.mem "out" 0=Cell.mk .real (value32 oneWord) := by
  have cast : (model rest).cast none .real .fp32 (value32 (resultWord Bool.true))=value32 oneWord := rfl
  have scalar := (congrArg ((model rest).cast none .real .fp32) (witness_dot Bool.true)).trans cast
  exact (candidate_zero rest witnessState).trans (congrArg (Cell.mk .real) scalar)
#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_a
#axiomsClean witness_b
#axiomsClean witness_dot
#axiomsClean original_output
#axiomsClean candidate_output
end
end VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph

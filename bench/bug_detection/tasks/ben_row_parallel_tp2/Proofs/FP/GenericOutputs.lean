import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.GenericStages
import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.Stages
import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.Arithmetic
import bench.support.FP.SiluExpansion
namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph.Generic
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph (base)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def aValues (mem : RegionName → Nat → Cell Carrier) (rows stride width start : Nat) : Values Carrier .bf16 [rows,width] :=
  fun i=>Cell.read .bf16 (mem "x" (i.1.val*stride+(i.2.1.val+start)))
def bValues (mem : RegionName → Nat → Cell Carrier) (cols stride width start : Nat) : Values Carrier .bf16 [width,cols] :=
  fun i=>Cell.read .bf16 (mem "weight" (i.2.1.val*stride+(i.1.val+start)))
def dotValues (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (rows cols stride width start : Nat) :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values (base rest)
    .bf16 .bf16 [] (aValues mem rows stride width start) (bValues mem cols stride width start)

def partialMem (rest : Algebra Carrier) (initial : State Carrier) (rows cols half : Nat) : RegionName → Nat → Cell Carrier :=
  (TileShape.allIndices [rows,cols]).foldl (fun mem i=>fun q offset=>
    if q="partial" ∧ offset=i.1.val*cols+i.2.1.val then
      Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 (dotValues rest initial.mem rows cols (2*half) half 0 i))
    else mem q offset) initial.mem

theorem original_at_zero (rest : Algebra Carrier) (rows cols width : Nat) (positive : 0<rows*cols) (initial : State Carrier) :
    (originalExecution rest rows cols width initial).val.mem "out" 0=Cell.mk .bf16
      ((model rest).cast none .fp32 .bf16
        (dotValues rest initial.mem rows cols width width 0 (FP.DenseTile.matrixIndex rows cols 0 positive))) := by
  simp only [originalExecution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "out" _ _ 0 positive]
  simp only [FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rfl

theorem body0_memory (rest : Algebra Carrier) (rows cols half : Nat) (initial : State Carrier)
    (hr : initial.regs .nat [rows] "r"=some (fun i=>i.1.val))
    (hk : initial.regs .nat [half] "k"=some (fun i=>i.1.val))
    (hj : initial.regs .nat [cols] "j"=some (fun i=>i.1.val)) :
    (body0Execution rest rows cols half initial hr hk hj).val.mem=partialMem rest initial rows cols half := by
  simp only [body0Execution,FP.SiluExpansion.scatter_memory]
  rfl

theorem body1_at_zero (rest : Algebra Carrier) (rows cols half : Nat) (initial : State Carrier)
    (hr : initial.regs .nat [rows] "r"=some (fun i=>i.1.val))
    (hk : initial.regs .nat [half] "k"=some (fun i=>i.1.val))
    (hj : initial.regs .nat [cols] "j"=some (fun i=>i.1.val))
    (positive : 0<rows*cols) :
    (body1Execution rest rows cols half initial hr hk hj).val.mem "out" 0=Cell.mk .bf16
      ((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "partial" 0))
        ((model rest).cast none .fp32 .bf16
          (dotValues rest initial.mem rows cols (2*half) half half (FP.DenseTile.matrixIndex rows cols 0 positive)))) := by
  simp only [body1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "out" _ _ 0 positive]
  simp only [FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rfl

theorem candidate_at_zero (rest : Algebra Carrier) (rows cols half : Nat) (positive : 0<rows*cols) (initial : State Carrier) :
    (candidateExecution rest rows cols half initial).val.mem "out" 0=Cell.mk .bf16
      ((model rest).binary none .bf16 .add
        (Cell.read .bf16 (partialMem rest initial rows cols half "partial" 0))
        ((model rest).cast none .fp32 .bf16
          (dotValues rest (partialMem rest initial rows cols half) rows cols (2*half) half half
            (FP.DenseTile.matrixIndex rows cols 0 positive)))) := by
  let start := (setupExecution rest rows cols half initial).val
  have hr : start.regs .nat [rows] "r"=some (fun i=>i.1.val) := by simp [start,setupExecution,State.setReg]
  have hk : start.regs .nat [half] "k"=some (fun i=>i.1.val) := by simp [start,setupExecution,State.setReg]
  have hj : start.regs .nat [cols] "j"=some (fun i=>i.1.val) := by simp [start,setupExecution,State.setReg]
  let first := body0Execution rest rows cols half start hr hk hj
  have hr' : first.val.regs .nat [rows] "r"=some (fun i=>i.1.val) := by
    simp [first,body0Execution,State.scatter_regs,State.setReg,hr,hk,hj]
  have hk' : first.val.regs .nat [half] "k"=some (fun i=>i.1.val) := by
    simp [first,body0Execution,State.scatter_regs,State.setReg,hr,hk,hj]
  have hj' : first.val.regs .nat [cols] "j"=some (fun i=>i.1.val) := by
    simp [first,body0Execution,State.scatter_regs,State.setReg,hr,hk,hj]
  let second := body1Execution rest rows cols half first.val hr' hk' hj'
  have assembled : (candidateExecution rest rows cols half initial).val=second.val := by rfl
  rw [assembled]
  have result := body1_at_zero rest rows cols half first.val hr' hk' hj' positive
  have memory : first.val.mem=partialMem rest initial rows cols half := body0_memory rest rows cols half start hr hk hj
  rw [memory] at result
  exact result
#axiomsClean body0_memory
#axiomsClean body1_at_zero

theorem partial_input (rest : Algebra Carrier) (initial : State Carrier) (rows cols half : Nat)
    (q : RegionName) (offset : Nat) (different : q≠"partial") :
    partialMem rest initial rows cols half q offset=initial.mem q offset := by
  have h := FP.DenseTile.matrix_frame rows cols "partial"
    (fun i=>Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 (dotValues rest initial.mem rows cols (2*half) half 0 i)))
    initial q offset (Or.inl different)
  rw [FP.SiluExpansion.scatter_memory] at h
  exact h

theorem partial_at_zero (rest : Algebra Carrier) (initial : State Carrier) (rows cols half : Nat)
    (positive : 0<rows*cols) :
    partialMem rest initial rows cols half "partial" 0=Cell.mk .bf16
      ((model rest).cast none .fp32 .bf16
        (dotValues rest initial.mem rows cols (2*half) half 0 (FP.DenseTile.matrixIndex rows cols 0 positive))) := by
  have h := FP.DenseTile.matrix_at_explicit rows cols "partial"
    (fun i=>Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 (dotValues rest initial.mem rows cols (2*half) half 0 i)))
    initial 0 positive
  rw [FP.SiluExpansion.scatter_memory] at h
  exact h
#axiomsClean partial_input
#axiomsClean partial_at_zero
#axiomsClean original_at_zero
#axiomsClean candidate_at_zero
end
end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph.Generic

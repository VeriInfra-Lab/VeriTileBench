import bench.bug_detection.tasks.mlp_tf32_matmul.Proofs.FP.Stages
import bench.support.FP.SiluExpansion
namespace VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def aValues (mem : RegionName → Nat → Cell Carrier) (rows width : Nat) : Values Carrier .real [rows,width] :=
  fun i=>Cell.read .real (mem "x" (i.1.val*width+i.2.1.val))
def bValues (mem : RegionName → Nat → Cell Carrier) (cols width : Nat) : Values Carrier .real [width,cols] :=
  fun i=>Cell.read .real (mem "weight" (i.2.1.val*width+i.1.val))
def dotValues (rounded : Bool) (mem : RegionName → Nat → Cell Carrier) (rows cols width : Nat) :=
  values rounded [] (aValues mem rows width) (bValues mem cols width)
theorem original_at_zero (rest : Algebra Carrier) (rows cols width : Nat) (positive : 0<rows*cols) (initial : State Carrier) :
    (originalExecution rest rows cols width initial).val.mem "out" 0=Cell.mk .real
      ((model rest).cast none .real .fp32
        (dotValues Bool.false initial.mem rows cols width (FP.DenseTile.matrixIndex rows cols 0 positive))) := by
  simp only [originalExecution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "out" _ _ 0 positive]
  simp only [dotValues,aValues,bValues,
    FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  all_goals rfl
#axiomsClean original_at_zero

theorem original_zero (rest : Algebra Carrier) (initial : State Carrier) :
    (originalExecution rest 64 2048 2048 initial).val.mem "out" 0=Cell.mk .real
      ((model rest).cast none .real .fp32
        (dotValues Bool.false initial.mem 64 2048 2048 ((0 : Fin 64),(0 : Fin 2048),PUnit.unit))) := by
  exact original_at_zero rest 64 2048 2048 (by decide) initial
#axiomsClean original_zero
theorem candidate_at_zero (rest : Algebra Carrier) (rows cols width : Nat) (positive : 0<rows*cols) (initial : State Carrier) :
    (candidateExecution rest rows cols width initial).val.mem "out" 0=Cell.mk .real
      ((model rest).cast none .real .fp32
        (dotValues Bool.true initial.mem rows cols width (FP.DenseTile.matrixIndex rows cols 0 positive))) := by
  simp only [candidateExecution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "out" _ _ 0 positive]
  simp only [dotValues,aValues,bValues,
    FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  all_goals rfl
#axiomsClean candidate_at_zero

theorem candidate_zero (rest : Algebra Carrier) (initial : State Carrier) :
    (candidateExecution rest 64 2048 2048 initial).val.mem "out" 0=Cell.mk .real
      ((model rest).cast none .real .fp32
        (dotValues Bool.true initial.mem 64 2048 2048 ((0 : Fin 64),(0 : Fin 2048),PUnit.unit))) := by
  exact candidate_at_zero rest 64 2048 2048 (by decide) initial
#axiomsClean candidate_zero
end
end VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph

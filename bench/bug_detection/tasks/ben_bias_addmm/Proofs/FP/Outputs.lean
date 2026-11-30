import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Stages
import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
open VeriTile Triton FP.Structural FP.DenseRoundtrip FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def aValues (initial : State Carrier) (rows width : Nat) : Values Carrier .bf16 [rows,width] :=
  fun i=>Cell.read .bf16 (initial.mem "x" (i.1.val*width+i.2.1.val))
def bValues (initial : State Carrier) (cols width : Nat) : Values Carrier .bf16 [width,cols] :=
  fun i=>Cell.read .bf16 (initial.mem "weight" (i.2.1.val*width+i.1.val))
def dotValues (rest : Algebra Carrier) (initial : State Carrier) (rows cols width : Nat) :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
      (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest))
    .bf16 .bf16 [] (aValues initial rows width) (bValues initial cols width)
def accDotValues (rest : Algebra Carrier) (initial : State Carrier) (rows cols width : Nat) :=
  accValues (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model rest) []
    (aValues initial rows width) (bValues initial cols width)
    (fun i=>(model rest).cast (some .fp32) .bf16 .real (Cell.read .bf16 (initial.mem "bias" i.2.1.val)))

theorem original_at_zero (rest : Algebra Carrier) (rows cols width : Nat)
    (positive : 0<rows*cols) (initial : State Carrier) :
    (originalExecution rest rows cols width initial).val.mem "out" 0 = Cell.mk .bf16
      ((model rest).binary none .bf16 .add
        ((model rest).cast none .fp32 .bf16
          (dotValues rest initial rows cols width (FP.DenseTile.matrixIndex rows cols 0 positive)))
        (Cell.read .bf16 (initial.mem "bias" 0))) := by
  simp only [originalExecution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "out" _ _ 0 positive]
  simp only [FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rfl

theorem candidate_at_zero (rest : Algebra Carrier) (rows cols width : Nat)
    (positive : 0<rows*cols) (initial : State Carrier) :
    (candidateExecution rest rows cols width initial).val.mem "out" 0 = Cell.mk .bf16
      ((model rest).cast none .real .bf16
        (accDotValues rest initial rows cols width (FP.DenseTile.matrixIndex rows cols 0 positive))) := by
  simp only [candidateExecution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "out" _ _ 0 positive]
  simp only [FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rfl
#axiomsClean original_at_zero
#axiomsClean candidate_at_zero
end
end VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph

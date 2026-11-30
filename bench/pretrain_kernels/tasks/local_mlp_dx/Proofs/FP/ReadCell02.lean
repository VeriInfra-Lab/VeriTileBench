import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution02

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 8500

def inputAOriginal8 (rows : Nat) (s : State Carrier) : Values Carrier .bf16 [rows,2048] :=
  fun (i,j,_)=>(s.mem "input1" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (j.val % 2048)))).read .bf16

def inputBOriginal8 (s : State Carrier) : Values Carrier .bf16 [2048,6144] :=
  fun (i,j,_)=>(s.mem "vmul_2" ((((i.val % 2048) * 6144) + (j.val % 6144)))).read .bf16

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values in
theorem dotCellOriginal8 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (i : Fin rows) (j : Fin 6144) :
    (execOriginal8 rest rows s).val.mem "vmm_3" (i.val*6144+j.val)=
      Cell.mk .bf16 ((profile rest).cast none .fp32 .bf16
        (dot rest (inputAOriginal8 rows s) (inputBOriginal8 s) (i,j,PUnit.unit))) := by
  simp only [execOriginal8]
  rw [matrix_observation]
  simp only [id_eq,ofFloat,toFloat,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right]
  unfold inputAOriginal8 inputBOriginal8
  rfl

#axiomsClean dotCellOriginal8

end
end VeriTile.Triton.FP.MLPBackwardDX

import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution03

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 8500

def inputAOriginal15 (rows : Nat) (s : State Carrier) : Values Carrier .bf16 [rows,6144] :=
  fun (i,j,_)=>(s.mem "vto_copy_4" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (j.val % 6144)))).read .bf16

def inputBOriginal15 (s : State Carrier) : Values Carrier .bf16 [6144,2048] :=
  fun (i,j,_)=>(s.mem "vmul_1" ((((i.val % 6144) * 2048) + (j.val % 2048)))).read .bf16

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values in
theorem dotCellOriginal15 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (i : Fin rows) (j : Fin 2048) :
    (execOriginal15 rest rows s).val.mem "vmm_4" (i.val*2048+j.val)=
      Cell.mk .bf16 ((profile rest).cast none .fp32 .bf16
        (dot rest (inputAOriginal15 rows s) (inputBOriginal15 s) (i,j,PUnit.unit))) := by
  simp only [execOriginal15]
  rw [matrix_observation]
  simp only [id_eq,ofFloat,toFloat,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right]
  unfold inputAOriginal15 inputBOriginal15
  rfl

#axiomsClean dotCellOriginal15

end
end VeriTile.Triton.FP.MLPBackwardDX

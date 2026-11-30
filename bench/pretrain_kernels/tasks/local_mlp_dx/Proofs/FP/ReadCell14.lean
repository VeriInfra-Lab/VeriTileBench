import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution14

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 8500

def inputACandidate16 (rows : Nat) (s : State Carrier) : Values Carrier .bf16 [rows,12288] :=
  fun (i,j,_)=>(s.mem "candidate_vcat_1" (((((((i.val * 12288) + j.val) / 1572864) % 2) * 1572864) + (((((i.val * 12288) + j.val) / 12288) % 128) * 12288) + (j.val % 12288)))).read .bf16

def inputBCandidate16 (s : State Carrier) : Values Carrier .bf16 [12288,2048] :=
  fun (i,j,_)=>(s.mem "candidate_vcat" ((((i.val % 12288) * 2048) + (j.val % 2048)))).read .bf16

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values in
theorem dotCellCandidate16 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (i : Fin rows) (j : Fin 2048) :
    (execCandidate16 rest rows s).val.mem "candidate_vmm_3" (i.val*2048+j.val)=
      Cell.mk .bf16 ((profile rest).cast none .fp32 .bf16
        (dot rest (inputACandidate16 rows s) (inputBCandidate16 s) (i,j,PUnit.unit))) := by
  simp only [execCandidate16]
  rw [matrix_observation]
  simp only [id_eq,ofFloat,toFloat,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right]
  unfold inputACandidate16 inputBCandidate16
  rfl

#axiomsClean dotCellCandidate16

end
end VeriTile.Triton.FP.MLPBackwardDX

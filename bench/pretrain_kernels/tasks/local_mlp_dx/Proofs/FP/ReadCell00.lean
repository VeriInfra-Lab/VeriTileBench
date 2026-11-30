import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution00

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 8500

theorem weightCellOriginal0 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (word : FP.Value .bf16)
    (atInput : (s.mem "parameter0" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))).read .bf16 = value16 word) :
    (execOriginal0 (witnessRest rest) n s).val.mem "vmul" i.val=Cell.mk .bf16 (value16 (weigh word)) := by
  simp only [execOriginal0]
  rw [PointwiseScratch.dense_at n "vmul" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,ofFloat,toFloat,atInput]
  exact congrArg (Cell.mk .bf16) (scaled_words rest word)

#axiomsClean weightCellOriginal0

theorem weightCellOriginal1 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (word : FP.Value .bf16)
    (atInput : (s.mem "parameter1" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))).read .bf16 = value16 word) :
    (execOriginal1 (witnessRest rest) n s).val.mem "vmul_1" i.val=Cell.mk .bf16 (value16 (weigh word)) := by
  simp only [execOriginal1]
  rw [PointwiseScratch.dense_at n "vmul_1" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,ofFloat,toFloat,atInput]
  exact congrArg (Cell.mk .bf16) (scaled_words rest word)

#axiomsClean weightCellOriginal1

theorem weightCellOriginal2 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (word : FP.Value .bf16)
    (atInput : (s.mem "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144)))).read .bf16 = value16 word) :
    (execOriginal2 (witnessRest rest) n s).val.mem "vmul_2" i.val=Cell.mk .bf16 (value16 (weigh word)) := by
  simp only [execOriginal2]
  rw [PointwiseScratch.dense_at n "vmul_2" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,ofFloat,toFloat,atInput]
  exact congrArg (Cell.mk .bf16) (scaled_words rest word)

#axiomsClean weightCellOriginal2

def inputAOriginal3 (rows : Nat) (s : State Carrier) : Values Carrier .bf16 [rows,2048] :=
  fun (i,j,_)=>(s.mem "input0" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (j.val % 2048)))).read .bf16

def inputBOriginal3 (s : State Carrier) : Values Carrier .bf16 [2048,6144] :=
  fun (i,j,_)=>(s.mem "vmul" ((((j.val % 6144) * 2048) + (i.val % 2048)))).read .bf16

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values in
theorem dotCellOriginal3 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (i : Fin rows) (j : Fin 6144) :
    (execOriginal3 rest rows s).val.mem "vmm" (i.val*6144+j.val)=
      Cell.mk .bf16 ((profile rest).cast none .fp32 .bf16
        (dot rest (inputAOriginal3 rows s) (inputBOriginal3 s) (i,j,PUnit.unit))) := by
  simp only [execOriginal3]
  rw [matrix_observation]
  simp only [id_eq,ofFloat,toFloat,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right]
  unfold inputAOriginal3 inputBOriginal3
  rfl

#axiomsClean dotCellOriginal3

end
end VeriTile.Triton.FP.MLPBackwardDX

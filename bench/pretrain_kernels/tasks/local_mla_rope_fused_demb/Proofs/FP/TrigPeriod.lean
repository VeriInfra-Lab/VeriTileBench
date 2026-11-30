import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig8
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig9
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig10
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig11
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig12
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig13
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 10000000
attribute [local irreducible] List.finRange TileShape.allIndices

def RepeatedHalf (mem : RegionName→Nat→Cell Word) (region : RegionName) : Prop :=
  ∀ (row : Fin 128) (entry : Fin 4),
    mem region (row.val*8+entry.val)=mem region (row.val*8+entry.val+4)

theorem halve (row : Fin 128) (entry : Fin 4) :
    row.val*8+entry.val<1024 ∧ row.val*8+entry.val+4<1024 := by
  have hr := row.isLt
  have he := entry.isLt
  omega

theorem phase_index (i : Nat) (inside : i<1024) :
    (i/8%128)*8+i%8=i := by omega

theorem periodOriginal8 (rest : Algebra Word) (s : State Word) (key : RepeatedHalf s.mem "vcat_2") :
    RepeatedHalf (runOriginal8 rest 1024 s).val.mem "vcos_1" := by
  intro row lane
  obtain ⟨first,last⟩ := halve row lane
  simp only [runOriginal8]
  rw [PointwiseScratch.dense_at 1024 "vcos_1" _ _ _ first,
      PointwiseScratch.dense_at 1024 "vcos_1" _ _ _ last]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,phase_index _ first,phase_index _ last,key row lane]

#axiomsClean periodOriginal8

theorem periodOriginal9 (rest : Algebra Word) (s : State Word) (key : RepeatedHalf s.mem "vcos_1") :
    RepeatedHalf (runOriginal9 rest 1024 s).val.mem "vmul_5" := by
  intro row lane
  obtain ⟨first,last⟩ := halve row lane
  simp only [runOriginal9]
  rw [PointwiseScratch.dense_at 1024 "vmul_5" _ _ _ first,
      PointwiseScratch.dense_at 1024 "vmul_5" _ _ _ last]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,phase_index _ first,phase_index _ last,key row lane]

#axiomsClean periodOriginal9

theorem periodOriginal10 (rest : Algebra Word) (s : State Word) (key : RepeatedHalf s.mem "vcat_2") :
    RepeatedHalf (runOriginal10 rest 1024 s).val.mem "vsin_1" := by
  intro row lane
  obtain ⟨first,last⟩ := halve row lane
  simp only [runOriginal10]
  rw [PointwiseScratch.dense_at 1024 "vsin_1" _ _ _ first,
      PointwiseScratch.dense_at 1024 "vsin_1" _ _ _ last]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,phase_index _ first,phase_index _ last,key row lane]

#axiomsClean periodOriginal10

theorem periodOriginal11 (rest : Algebra Word) (s : State Word) (key : RepeatedHalf s.mem "vsin_1") :
    RepeatedHalf (runOriginal11 rest 1024 s).val.mem "vmul_6" := by
  intro row lane
  obtain ⟨first,last⟩ := halve row lane
  simp only [runOriginal11]
  rw [PointwiseScratch.dense_at 1024 "vmul_6" _ _ _ first,
      PointwiseScratch.dense_at 1024 "vmul_6" _ _ _ last]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,phase_index _ first,phase_index _ last,key row lane]

#axiomsClean periodOriginal11

theorem periodOriginal12 (rest : Algebra Word) (s : State Word) (key : RepeatedHalf s.mem "vmul_5") :
    RepeatedHalf (runOriginal12 rest 1024 s).val.mem "vto_copy_5" := by
  intro row lane
  obtain ⟨first,last⟩ := halve row lane
  simp only [runOriginal12]
  rw [PointwiseScratch.dense_at 1024 "vto_copy_5" _ _ _ first,
      PointwiseScratch.dense_at 1024 "vto_copy_5" _ _ _ last]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,phase_index _ first,phase_index _ last,key row lane]

#axiomsClean periodOriginal12

theorem periodOriginal13 (rest : Algebra Word) (s : State Word) (key : RepeatedHalf s.mem "vmul_6") :
    RepeatedHalf (runOriginal13 rest 1024 s).val.mem "vto_copy_6" := by
  intro row lane
  obtain ⟨first,last⟩ := halve row lane
  simp only [runOriginal13]
  rw [PointwiseScratch.dense_at 1024 "vto_copy_6" _ _ _ first,
      PointwiseScratch.dense_at 1024 "vto_copy_6" _ _ _ last]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,phase_index _ first,phase_index _ last,key row lane]

#axiomsClean periodOriginal13

end
end VeriTile.Triton.FP.MLARotary.Prefix

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage71
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage72
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage73
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage74
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage75
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage76

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.SecondScoreReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem stage71 (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 131072)
    (rotary : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp zero32))
    (latent : MemoryAs s "candidate_vmm_5" 131072 (fun _ => fp scoreWord)) :
    MemoryAs (SecondStage71.evaluate rest rows s).val "candidate_vadd_8" rows (fun _ => fp scoreWord) := by
  intro i inside
  simp only [SecondStage71.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vadd_8" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have atCell : i/16384%8*16384+i/128%128*128+i%128 < 131072 := by omega
  rw [rotary _ atCell,read_fp,latent _ atCell,read_fp]
  change fp (FP.add .ieeeValue zero32 scoreWord) = fp scoreWord
  exact congrArg fp (by decide +kernel)

#axiomsClean stage71

theorem stage72 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vadd_8" 131072 (fun a=>fp scoreWord)) :
    MemoryAs (SecondStage72.evaluate rest rows s).val "candidate_vmul_20" rows (fun a=>fp scaledScore) := by
  intro i inside
  simp only [SecondStage72.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmul_20" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have index : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  rw [in0 _ index,read_fp,(mapped_literals rest _).2.2.2.2.2.2.2.1]
  rfl

#axiomsClean stage72

theorem stage73 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤128)
 :
    MemoryAs (SecondStage73.evaluate rest rows s).val "candidate_vadd_9" rows (fun a=>signed ((a : Int)+128)) := by
  intro i inside
  simp only [SecondStage73.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vadd_9" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rfl

#axiomsClean stage73

theorem stage74 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤128)
    (in0 : MemoryAs s "candidate_vadd_9" 128 (fun a=>signed ((a : Int)+128))) :
    MemoryAs (SecondStage74.evaluate rest rows s).val "candidate_vsub_3" rows (fun a=>signed (a : Int)) := by
  intro i inside
  simp only [SecondStage74.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsub_3" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rw [in0 _ (by omega),read_signed]
  change signed ((i : Int)+128-128)=_
  rw [Int.add_sub_cancel]

#axiomsClean stage74

theorem stage75 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤16384)
    (in0 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int))) :
    MemoryAs (SecondStage75.evaluate rest rows s).val "candidate_vgt_1" rows (fun a=>predicate (causalOff a)) := by
  intro i inside
  simp only [SecondStage75.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vgt_1" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have valid : i/128%128<128 := by omega
  simp only [in0 _ valid,read_signed]
  rfl

#axiomsClean stage75

theorem stage76 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (in1 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledScore)) :
    MemoryAs (SecondStage76.evaluate rest rows s).val "candidate_vmasked_fill_3" rows (fun a=>fp (newCausalWord a)) := by
  intro i inside
  simp only [SecondStage76.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmasked_fill_3" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have x : i/128%128*128+i%128<16384 := by omega
  have y : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  simp only [in0 _ x,read_predicate,causal_wrap,in1 _ y,read_fp]
  unfold newCausalWord
  cases causalOff i <;> rfl

#axiomsClean stage76

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.SecondScoreReadback

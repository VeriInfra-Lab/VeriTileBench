import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate51
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate52
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate53
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate54
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate64
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate65
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem packedWordCandidate51 (a b c d : Nat) (fita : a<2) (fitb : b<128) (fitc : c<8) (fitd : d<128) :
    a*196608+b*1536+c*192+d<393216 := by omega

theorem packedLaneCandidate51 (a b c d : Nat) (fit : d<192) :
    (a*196608+b*1536+c*192+d)%192=d := by omega

theorem assembledLaneCandidate51 (a b last : Nat) (fit : last<128) :
    (a*1024+b*128+last)%128=last := by omega

theorem rotaryBoundCandidate51 (a b c d : Nat) (fa : a<2) (fb : b<8) (fc : c<128) (fd : d<64) :
    a*65536+b*8192+c*64+d<131072 := by omega

theorem stageWordsCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤393216)
    (origin : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))))
    (rotary : MemoryAs s "candidate_vcat" 131072 (fun _=>bf plus16)) :
    MemoryAs (runCandidate51 rest rows s).val "candidate_vcat_2" rows
      (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate51]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  let p := i / 1536 % 256 * 1024 + i / 192 % 8 * 128 + i % 192
  have leftIn : p / 131072 % 2 * 196608 + p / 1024 % 128 * 1536 + p / 128 % 8 * 192 + p % 128 < 393216 := by
    exact packedWordCandidate51 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have rightIn : (i / 1536 % 256 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) / 65536 % 2 * 65536 + (i / 1536 % 256 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) / 64 % 8 * 8192 + (i / 1536 % 256 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) / 512 % 128 * 64 + (i / 1536 % 256 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) % 64 < 131072 :=
    rotaryBoundCandidate51 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  by_cases enabled : i%192<128
  · rw [if_pos enabled]
    have atLane : (p / 131072 % 2 * 196608 + p / 1024 % 128 * 1536 + p / 128 % 8 * 192 + p % 128)%192=i%192 := by
      have pLane : p%128=i%192 := by
        dsimp only [p]
        exact assembledLaneCandidate51 _ _ _ enabled
      rw [pLane]
      exact packedLaneCandidate51 _ _ _ _ (by omega)
    change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
      ((s.mem "candidate_vmm_1" (p / 131072 % 2 * 196608 + p / 1024 % 128 * 1536 + p / 128 % 8 * 192 + p % 128)).read .bf16))=_
    rw [origin _ leftIn,read_bf,atLane]
    rfl
  · rw [if_neg enabled,rotary _ rightIn,read_bf]
    have notHead : ¬ i%192=0 := by
      intro atZero
      apply enabled
      rw [atZero]
      decide
    rw [show decide (i%192=0)=Bool.false from decide_eq_false notHead]
    rfl

#axiomsClean stageWordsCandidate51
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem packedWordCandidate52 (a b c : Nat) (fita : a<256) (fitb : b<8) (fitc : c<128) :
    a*1024+b*128+c<262144 := by omega

theorem packedLaneCandidate52 (a b c : Nat) (fit : c<128) :
    (a*1024+b*128+c)%128=c := by omega

theorem assembledLaneCandidate52 (a b last : Nat) (fit : last<128) :
    (a*1024+b*128+last)%128=last := by omega

theorem rotaryBoundCandidate52 (a b c : Nat) (fa : a<2) (fb : b<128) (fc : c<64) :
    a*8192+b*64+c<16384 := by omega

theorem stageWordsCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤393216)
    (origin : MemoryAs s "candidate_vbmm" 262144 (fun a=>bf (witnessHead Bool.false (decide (a%128=0)))))
    (rotary : MemoryAs s "candidate_vcat_1" 16384 (fun _=>bf plus16)) :
    MemoryAs (runCandidate52 rest rows s).val "candidate_vcat_3" rows
      (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate52]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  let p := i / 1536 % 256 * 1024 + i / 192 % 8 * 128 + i % 192
  have leftIn : p / 1024 % 256 * 1024 + p / 128 % 8 * 128 + p % 128 < 262144 := by
    exact packedWordCandidate52 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have rightIn : (i / 1536 % 256 * 64 + (i % 192 - 128)) / 8192 % 2 * 8192 + (i / 1536 % 256 * 64 + (i % 192 - 128)) / 64 % 128 * 64 + (i / 1536 % 256 * 64 + (i % 192 - 128)) % 64 < 16384 :=
    rotaryBoundCandidate52 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have sameRemainder : (i / 1536 % 256 * 64 + (i % 192 - 128)) % 64 =
      (i % 192 - 128) % 64 := by omega
  by_cases enabled : i%192<128
  · rw [if_pos enabled]
    have atLane : (p / 1024 % 256 * 1024 + p / 128 % 8 * 128 + p % 128)%128=i%192 := by
      have pLane : p%128=i%192 := by
        dsimp only [p]
        exact assembledLaneCandidate52 _ _ _ enabled
      rw [pLane]
      exact packedLaneCandidate52 _ _ _ (by omega)
    change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
      ((s.mem "candidate_vbmm" (p / 1024 % 256 * 1024 + p / 128 % 8 * 128 + p % 128)).read .bf16))=_
    rw [origin _ leftIn,read_bf,atLane]
    rfl
  · rw [sameRemainder] at rightIn
    rw [if_neg enabled, rotary _ rightIn, read_bf]
    have notHead : ¬ i%192=0 := by
      intro atZero
      apply enabled
      rw [atZero]
      decide
    rw [show decide (i%192=0)=Bool.false from decide_eq_false notHead]
    rfl

#axiomsClean stageWordsCandidate52
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤196608)
    (source : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0))))) :
    MemoryAs (runCandidate53 rest rows s).val "candidate_vto_copy_20" rows
      (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate53]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_20" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have address : i/192%128*1536+i/24576%8*192+i%192<393216 := by omega
  have lane : (i/192%128*1536+i/24576%8*192+i%192)%192=i%192 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate53
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤196608)
    (source : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0))))) :
    MemoryAs (runCandidate54 rest rows s).val "candidate_vto_copy_21" rows
      (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate54]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_21" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have address : i/192%128*1536+i/24576%8*192+i%192<393216 := by omega
  have lane : (i/192%128*1536+i/24576%8*192+i%192)%192=i%192 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate54
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤196608)
    (source : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0))))) :
    MemoryAs (runCandidate64 rest rows s).val "candidate_vto_copy_23" rows
      (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate64]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_23" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have address : i/192%128*1536+i/24576%8*192+i%192+196608<393216 := by omega
  have lane : (i/192%128*1536+i/24576%8*192+i%192+196608)%192=i%192 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate64
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤196608)
    (source : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0))))) :
    MemoryAs (runCandidate65 rest rows s).val "candidate_vto_copy_24" rows
      (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate65]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_24" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have address : i/192%128*1536+i/24576%8*192+i%192+196608<393216 := by omega
  have lane : (i/192%128*1536+i/24576%8*192+i%192+196608)%192=i%192 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate65
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

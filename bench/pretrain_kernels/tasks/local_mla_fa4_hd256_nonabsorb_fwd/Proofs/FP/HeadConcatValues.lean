import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.HeadConcatStages
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateHeadConcatStages
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Triton.FP.HD256NonAbsorbScore

open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (origin : MemoryAs s "vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))))
    (rotary : MemoryAs s "vcat" 131072 (fun _ => bf plus16)) :
    MemoryAs (runOriginal52 rest rows s).val "vcat_2" rows
      (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runOriginal52, runOriginal52At]
  rw [PointwiseScratch.dense_at rows "vcat_2" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  let p := i/262144%2*262144+i/256%128*2048+i/32768%8*256+i%256
  let left := p/262144%2*262144+p/2048%128*2048+p%2048
  let right := i/262144%2*65536+i/32768%8*8192+i/256%128*64+(i%256-192)%64
  by_cases active : i % 256 < 192
  · have leftBound : left < 524288 := by
      dsimp only [left, p]
      omega
    have lane : left % 256 = i % 256 := by
      dsimp only [left, p]
      omega
    rw [if_pos active, origin left leftBound, read_bf, lane]
    rfl
  · have rightBound : right < 131072 := by
      dsimp only [right]
      omega
    have absent : i % 256 ≠ 0 := by omega
    rw [if_neg active, rotary right rightBound, read_bf, decide_eq_false absent]
    rfl

#axiomsClean stageWordsOriginal52

theorem stageWordsOriginal53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (origin : MemoryAs s "vmm_3" 917504 (fun a => bf (headLane Bool.false (decide (a % 448 = 0)))))
    (rotary : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16)) :
    MemoryAs (runOriginal53 rest rows s).val "vcat_3" rows
      (fun a => bf (headLane Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runOriginal53, runOriginal53At]
  rw [PointwiseScratch.dense_at rows "vcat_3" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  let p := i/262144%2*458752+i/256%128*3584+i/32768%8*448+i%256
  let left := p/458752%2*458752+p/3584%128*3584+p%3584
  let right := i/262144%2*8192+i/256%128*64+(i%256-192)%64
  by_cases active : i % 256 < 192
  · have leftBound : left < 917504 := by
      dsimp only [left, p]
      omega
    have lane : left % 448 = i % 256 := by
      dsimp only [left, p]
      omega
    rw [if_pos active, origin left leftBound, read_bf, lane]
    rfl
  · have rightBound : right < 16384 := by
      dsimp only [right]
      omega
    have absent : i % 256 ≠ 0 := by omega
    rw [if_neg active, rotary right rightBound, read_bf, decide_eq_false absent]
    rfl

#axiomsClean stageWordsOriginal53

theorem stageWordsCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (origin : MemoryAs s "candidate_vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))))
    (rotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    MemoryAs (runCandidate51 rest rows s).val "candidate_vcat_2" rows
      (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate51]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  let p := i/2048%256*1536+i/256%8*192+i%256
  let left := p/196608%2*262144+p/1536%128*2048+p/192%8*256+p%192
  let right := (i/2048%256*512+i/256%8*64+(i%256-192))/65536%2*65536+(i/2048%256*512+i/256%8*64+(i%256-192))/64%8*8192+(i/2048%256*512+i/256%8*64+(i%256-192))/512%128*64+(i/2048%256*512+i/256%8*64+(i%256-192))%64
  by_cases active : i % 256 < 192
  · have leftBound : left < 524288 := by
      dsimp only [left, p]
      omega
    have lane : left % 256 = i % 256 := by
      dsimp only [left, p]
      omega
    rw [if_pos active, origin left leftBound, read_bf, lane]
    rfl
  · have rightBound : right < 131072 := by
      dsimp only [right]
      omega
    have absent : i % 256 ≠ 0 := by omega
    rw [if_neg active, rotary right rightBound, read_bf, decide_eq_false absent]
    rfl

#axiomsClean stageWordsCandidate51

theorem stageWordsCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (origin : MemoryAs s "candidate_vbmm" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))))
    (rotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    MemoryAs (runCandidate52 rest rows s).val "candidate_vcat_3" rows
      (fun a => bf (headLane Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate52]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  let p := i/2048%256*1536+i/256%8*192+i%256
  let left := p/1536%256*1536+p/192%8*192+p%192
  let right := (i/2048%256*64+(i%256-192))/8192%2*8192+(i/2048%256*64+(i%256-192))/64%128*64+(i%256-192)%64
  by_cases active : i % 256 < 192
  · have leftBound : left < 393216 := by
      dsimp only [left, p]
      omega
    have lane : left % 192 = i % 256 := by
      dsimp only [left, p]
      omega
    rw [if_pos active, origin left leftBound, read_bf, lane]
    rfl
  · have rightBound : right < 16384 := by
      dsimp only [right]
      omega
    have absent : i % 256 ≠ 0 := by omega
    rw [if_neg active, rotary right rightBound, read_bf, decide_eq_false absent]
    rfl

#axiomsClean stageWordsCandidate52

theorem stageWordsCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_2" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate53 rest rows s).val "candidate_vto_copy_20" rows
      (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate53]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_20" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate53

theorem stageWordsCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_3" 524288 (fun a => bf (headLane Bool.false (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate54 rest rows s).val "candidate_vto_copy_21" rows
      (fun a => fp (headLane32 Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate54]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_21" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate54

theorem stageWordsCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_2" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate64 rest rows s).val "candidate_vto_copy_23" rows
      (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate64]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_23" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256+262144<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256+262144)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate64

theorem stageWordsCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_3" 524288 (fun a => bf (headLane Bool.false (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate65 rest rows s).val "candidate_vto_copy_24" rows
      (fun a => fp (headLane32 Bool.false (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate65]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_24" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256+262144<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256+262144)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate65

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

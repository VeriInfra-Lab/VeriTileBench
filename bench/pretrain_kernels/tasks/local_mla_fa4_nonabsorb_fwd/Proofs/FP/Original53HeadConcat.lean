import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original53

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem assembledLaneOriginal53 (n m h lane : Nat) (fit : lane<256) :
    (n*262144+m*2048+h*256+lane)%256=lane := by omega

theorem packedWordOriginal53 (b r lane : Nat) (bf : b<2) (rf : r<128) (lf : lane<2048) :
    b*262144+r*2048+lane<524288 := by omega

theorem packedLaneOriginal53 (b r lane : Nat) :
    (b*262144+r*2048+lane)%256=lane%256 := by omega

theorem rotaryBoundOriginal53 (a b c : Nat) (fa : a<2) (fb : b<128) (fc : c<64) :
    a*8192+b*64+c<16384 := by omega

theorem stageWordsOriginal53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤393216)
    (origin : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (rotary : MemoryAs s "vcat_1" 16384 (fun _=>bf plus16)) :
    MemoryAs (runOriginal53 rest rows s).val "vcat_3" rows
      (fun a=>bf (headLane Bool.false (decide (a%192=0)))) := by
  intro i inside
  simp only [runOriginal53At]
  rw [PointwiseScratch.dense_at rows "vcat_3" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  let p := i / 196608 % 2 * 262144 + i / 192 % 128 * 2048 + i / 24576 % 8 * 256 + i % 192
  have leftIn : p / 262144 % 2 * 262144 + p / 2048 % 128 * 2048 + p % 2048 < 524288 := by
    exact packedWordOriginal53 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have rightIn : i / 196608 % 2 * 8192 + i / 192 % 128 * 64 + (i % 192 - 128) % 64 < 16384 :=
    rotaryBoundOriginal53 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  by_cases enabled : i%192<128
  · rw [if_pos enabled]
    have atLane : (p / 262144 % 2 * 262144 + p / 2048 % 128 * 2048 + p % 2048)%256=i%192 := by
      have pLane : p%256=i%192 := by
        dsimp only [p]
        exact assembledLaneOriginal53 _ _ _ _ (by omega)
      rw [packedLaneOriginal53]
      have aligned : p%2048%256=p%256 := by
        exact Nat.mod_mod_of_dvd p (by decide)
      rw [aligned,pLane]
    change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
      ((s.mem "vmm_3" (p / 262144 % 2 * 262144 + p / 2048 % 128 * 2048 + p % 2048)).read .bf16))=_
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

#axiomsClean stageWordsOriginal53
end
end VeriTile.Triton.FP.NonAbsorbWideScore

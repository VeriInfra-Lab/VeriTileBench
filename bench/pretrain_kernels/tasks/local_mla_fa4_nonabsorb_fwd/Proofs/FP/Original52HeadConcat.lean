import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original52

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem assembledLaneOriginal52 (n m h lane : Nat) (fit : lane<192) :
    (n*196608+m*1536+h*192+lane)%192=lane := by omega

theorem packedWordOriginal52 (b r lane : Nat) (bf : b<2) (rf : r<128) (lf : lane<1536) :
    b*196608+r*1536+lane<393216 := by omega

theorem packedLaneOriginal52 (b r lane : Nat) :
    (b*196608+r*1536+lane)%192=lane%192 := by omega

theorem rotaryBoundOriginal52 (a b c d : Nat) (fa : a<2) (fb : b<8) (fc : c<128) (fd : d<64) :
    a*65536+b*8192+c*64+d<131072 := by omega

theorem stageWordsOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤393216)
    (origin : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (rotary : MemoryAs s "vcat" 131072 (fun _=>bf plus16)) :
    MemoryAs (runOriginal52 rest rows s).val "vcat_2" rows
      (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  intro i inside
  simp only [runOriginal52At]
  rw [PointwiseScratch.dense_at rows "vcat_2" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  let p := i / 196608 % 2 * 196608 + i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192
  have leftIn : p / 196608 % 2 * 196608 + p / 1536 % 128 * 1536 + p % 1536 < 393216 := by
    exact packedWordOriginal52 _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have rightIn : i / 196608 % 2 * 65536 + i / 24576 % 8 * 8192 + i / 192 % 128 * 64 + (i % 192 - 128) % 64 < 131072 :=
    rotaryBoundOriginal52 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  by_cases enabled : i%192<128
  · rw [if_pos enabled]
    have atLane : (p / 196608 % 2 * 196608 + p / 1536 % 128 * 1536 + p % 1536)%192=i%192 := by
      have pLane : p%192=i%192 := by
        dsimp only [p]
        exact assembledLaneOriginal52 _ _ _ _ (by omega)
      rw [packedLaneOriginal52]
      have aligned : p%1536%192=p%192 := by
        exact Nat.mod_mod_of_dvd p (by decide)
      rw [aligned,pLane]
    change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
      ((s.mem "vmm_1" (p / 196608 % 2 * 196608 + p / 1536 % 128 * 1536 + p % 1536)).read .bf16))=_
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

#axiomsClean stageWordsOriginal52
end
end VeriTile.Triton.FP.NonAbsorbWideScore

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate51

namespace VeriTile.Triton.FP.NonAbsorbWideScore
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
    (origin : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (rotary : MemoryAs s "candidate_vcat" 131072 (fun _=>bf plus16)) :
    MemoryAs (runCandidate51 rest rows s).val "candidate_vcat_2" rows
      (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate51]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i inside]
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
end VeriTile.Triton.FP.NonAbsorbWideScore

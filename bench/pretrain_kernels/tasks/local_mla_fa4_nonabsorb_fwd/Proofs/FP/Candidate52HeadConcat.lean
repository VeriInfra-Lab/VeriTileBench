import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate52

namespace VeriTile.Triton.FP.NonAbsorbWideScore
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
    (origin : MemoryAs s "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))))
    (rotary : MemoryAs s "candidate_vcat_1" 16384 (fun _=>bf plus16)) :
    MemoryAs (runCandidate52 rest rows s).val "candidate_vcat_3" rows
      (fun a=>bf (headLane Bool.false (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate52]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ i inside]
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
end VeriTile.Triton.FP.NonAbsorbWideScore

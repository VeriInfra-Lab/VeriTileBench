import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal56

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem mask_address (bank row col : Nat) (a : bank<2) (b : row<128) (c : col<128) :
    bank*16384+row*128+col<32768 := by omega

theorem stageWordsOriginal56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤262144)
    (in0 : MemoryAs s "vmul_20" 262144 (fun a=>bf positiveInf16))
    (in1 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a))) :
    MemoryAs (runOriginal56 rest rows s).val "vadd_6" rows (fun a=>bf positiveInf16) := by
  intro i inside
  simp only [runOriginal56]
  rw [PointwiseScratch.dense_at rows "vadd_6" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have x : i/131072%2*131072+i/16384%8*16384+i/128%128*128+i%128<262144 := by omega
  have y : i/131072%2*16384+i/128%128*128+i%128<32768 :=
    mask_address _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [in0 _ x,read_bf,in1 _ y,read_bf]
  change bf (FP.add .ieeeValue positiveInf16 (oldCausalWord _))=_
  rw [inf_mask]

#axiomsClean stageWordsOriginal56
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores

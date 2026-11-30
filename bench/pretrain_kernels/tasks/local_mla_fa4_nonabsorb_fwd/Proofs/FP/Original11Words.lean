import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original11

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 393216) (source : MemoryAs s "vmul_2" 393216 (fun i=> fp (FP.mul .ieeeValue (queryHeads i) inverse16))) :
    MemoryAs (runOriginal11 rest rows s).val "vto_copy_2" rows (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) := by
  intro i atResult
  simp only [runOriginal11]
  rw [PointwiseScratch.dense_at rows "vto_copy_2" _ _ i atResult]
  dsimp only
  have index : i/256%1536*256+i%256=i := by
    have row : i/256 < 1536 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  change bf (FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (queryHeads i) inverse16))=_
  unfold queryHeads
  split
  · simpa only [if_pos ‹_›] using congrArg bf (head_values.1)
  · rw [strict_zero.2.2.1,strict_zero.2.2.2.2.2.2.1]

#axiomsClean stageWordsOriginal11
end
end VeriTile.Triton.FP.NonAbsorbWideScore

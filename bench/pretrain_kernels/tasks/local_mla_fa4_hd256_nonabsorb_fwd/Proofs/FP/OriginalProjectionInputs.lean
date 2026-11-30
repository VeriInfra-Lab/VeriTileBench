import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionInputStages

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 524288) (source : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i))) :
    MemoryAs (runOriginal3 rest rows s).val "vmul_2" rows (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) := by
  intro i atResult
  simp only [runOriginal3]
  rw [PointwiseScratch.dense_at rows "vmul_2" _ _ i atResult]
  dsimp only
  have index : i/256%2048*256+i%256=i := by
    have row : i/256 < 2048 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals (projectionRest rest) _).2.2.2.1]
  rfl

#axiomsClean stageWordsOriginal3
theorem stageWordsOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 917504) (source : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i))) :
    MemoryAs (runOriginal7 rest rows s).val "vmul_5" rows (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) := by
  intro i atResult
  simp only [runOriginal7]
  rw [PointwiseScratch.dense_at rows "vmul_5" _ _ i atResult]
  dsimp only
  have index : i/256%3584*256+i%256=i := by
    have row : i/256 < 3584 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals (projectionRest rest) _).2.2.2.1]
  rfl

#axiomsClean stageWordsOriginal7
theorem stageWordsOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 524288) (source : MemoryAs s "vmul_2" 524288 (fun i=> fp (FP.mul .ieeeValue (queryHeads i) inverse16))) :
    MemoryAs (runOriginal11 rest rows s).val "vto_copy_2" rows (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) := by
  intro i atResult
  simp only [runOriginal11]
  rw [PointwiseScratch.dense_at rows "vto_copy_2" _ _ i atResult]
  dsimp only
  have index : i/256%2048*256+i%256=i := by
    have row : i/256 < 2048 := by omega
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
theorem stageWordsOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 917504) (source : MemoryAs s "vmul_5" 917504 (fun i=> fp (FP.mul .ieeeValue (keyHeads i) inverse16))) :
    MemoryAs (runOriginal14 rest rows s).val "vto_copy_5" rows (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) := by
  intro i atResult
  simp only [runOriginal14]
  rw [PointwiseScratch.dense_at rows "vto_copy_5" _ _ i atResult]
  dsimp only
  have index : i/256%3584*256+i%256=i := by
    have row : i/256 < 3584 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  change bf (FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (keyHeads i) inverse16))=_
  unfold keyHeads
  split
  · simpa only [if_pos ‹_›] using congrArg bf (head_values.2.1)
  · rw [strict_zero.2.2.1,strict_zero.2.2.2.2.2.2.1]

#axiomsClean stageWordsOriginal14
theorem stageWordsOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 1048576) (source : MemoryAs s "vmul_6" 1048576 (fun i=> fp zero32)) :
    MemoryAs (runOriginal15 rest rows s).val "vto_copy_6" rows (fun i => bf plus16) := by
  intro i atResult
  simp only [runOriginal15]
  rw [PointwiseScratch.dense_at rows "vto_copy_6" _ _ i atResult]
  dsimp only
  have index : i/2048%512*2048+i%2048=i := by
    have row : i/2048 < 512 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  change bf (FP.cast .bf16 .ieeeValue zero32)=_
  rw [strict_zero.2.2.2.2.2.2.1]

#axiomsClean stageWordsOriginal15
end
end VeriTile.Triton.FP.HD256NonAbsorbScore

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal62

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal62 (rest : Algebra Word) (rows : Nat) (s : State Word) (positive : 0<rows)
    (input : s.mem "vmm_4" 0=bf nan16) :
    (runOriginal62 rest rows s).val.mem "out" 0=bf nan16 := by
  simp only [runOriginal62]
  rw [PointwiseScratch.dense_at rows "out" _ _ 0 positive]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change (Cell.mk .bf16 ((s.mem "vmm_4" 0).read .bf16))=_
  rw [input]
  rfl

#axiomsClean stageWordsOriginal62

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ValueReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputStage80

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ConcatReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model canonical_fp32_load)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ValueReadback (ZeroProducts cast_readback)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (first : ZeroProducts s "candidate_vmm_4" 524288)
    (second : ZeroProducts s "candidate_vmm_6" 524288) :
    ZeroProducts (OutputStage80.evaluate rest rows s).val "candidate_vcat_2" rows := by
  intro i bounded
  simp only [OutputStage80.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i bounded]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  split
  · apply cast_readback
    apply first
    omega
  · apply cast_readback
    apply second
    omega

#axiomsClean words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ConcatReadback

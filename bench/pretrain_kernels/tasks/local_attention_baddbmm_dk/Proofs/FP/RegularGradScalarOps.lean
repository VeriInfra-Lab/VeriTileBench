import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSeed
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

theorem regular_dense_cell_address (i : Nat) (within : i<524288) :
    (i/262144)%2*262144+(i/16384)%16*16384+(i/128)%128*128+i%128=i := by omega

theorem regular_tile_cell_address (i : Nat) (within : i<524288) :
    (i/16384)%32*16384+(i/128)%128*128+i%128=i := by omega

theorem regular_widen_grad_word (rest : Algebra Carrier) (x : FP.Value .bf16) :
    (profile Bool.false rest).cast (some .fp32) .bf16 .real (value16 x)=value32 (FP.cast .fp32 .ieeeValue x) := rfl

theorem regular_round_grad_word (rest : Algebra Carrier) (x : FP.Value .fp32) :
    (profile Bool.false rest).cast none .real .bf16 (value32 x)=value16 (FP.cast .bf16 .ieeeValue x) := rfl

theorem regular_scale_grad_word (rest : Algebra Carrier) (x : FP.Value .bf16) :
    (profile Bool.false rest).cast none .bf16 .bf16
      ((profile Bool.false rest).binary none .bf16 .mul (value16 x)
        ((profile Bool.false rest).cast none .real .bf16
          ((profile Bool.false rest).literal none .real (scaleLiteral Bool.false)))) =
      value16 (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue (scaleWord Bool.false))) := by
  rw [scale_literal]
  rfl

theorem regular_mask_grad_word (rest : Algebra Carrier) (masked : Bool) :
    (profile Bool.false rest).cast (some .fp32) .real .real
      (if masked then (profile Bool.false rest).literal (some .fp32) .real 0.0
        else value32 zero32) = value32 zero32 := by
  rw [zero_decimal_literal]
  cases masked <;> rfl

#axiomsClean regular_scale_grad_word
#axiomsClean regular_mask_grad_word
end
end VeriTile.Triton.FP.BaddbmmMask

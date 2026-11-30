import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyDotWords
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

theorem key_batch0_address (q j : Fin 128) :
    ((q.val*128+j.val)/65536)%2*65536 + ((q.val*128+j.val)/16384)%4*16384 +
      ((q.val*128+j.val)/128)%128*128 + (q.val*128+j.val)%128 = q.val*128+j.val := by
  have hq:=q.isLt
  have hj:=j.isLt
  omega

theorem exact_widenBF (rest : Algebra Carrier) (x : FP.Value .bf16) :
    (profile Bool.true rest).cast (some .fp32) .bf16 .real (value16 x)=value32 (FP.cast .fp32 .ieeeValue x) := rfl

theorem exact_narrowBF (rest : Algebra Carrier) (x : FP.Value .fp32) :
    (profile Bool.true rest).cast none .real .bf16 (value32 x)=value16 (FP.cast .bf16 .ieeeValue x) := rfl

theorem exact_keyScale (rest : Algebra Carrier) (x : FP.Value .bf16) :
    (profile Bool.true rest).cast none .bf16 .bf16
      ((profile Bool.true rest).binary none .bf16 .mul (value16 x)
        ((profile Bool.true rest).cast none .real .bf16
          ((profile Bool.true rest).literal none .real (scaleLiteral Bool.true))))=
      value16 (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue (scaleWord Bool.true))) := by
  rw [scale_literal]
  rfl

theorem exact_zeroMask (rest : Algebra Carrier) (mask : Bool) :
    (profile Bool.true rest).cast (some .fp32) .real .real
      (if mask then (profile Bool.true rest).literal (some .fp32) .real 0.0
       else value32 zero32) = value32 zero32 := by
  rw [zero_decimal_literal]
  cases mask <;> rfl

#axiomsClean exact_keyScale
#axiomsClean exact_zeroMask
end
end VeriTile.Triton.FP.BaddbmmMask

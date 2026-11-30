import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original14
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal14At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vto_copy_1") (r1 : 320 ≤ b "vmax_1_value") (fit : rows ≤ 327680) (capacity : rows ≤ b "vsub_3") :
    ∃ t, WriteStep (model rest) b (widthOriginal14 rows).surfaceBody "vsub_3" rows s t := by
  let next := runOriginal14 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal14 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal14 rest rows s⟩

theorem stepOriginal14 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original14.surfaceBody "vsub_3" 327680 s t := by
  rw [←widthOriginal14_exact]
  exact stepOriginal14At rest b 327680 s (fit "vto_copy_1" 327680 (by decide)) (fit "vmax_1_value" 320 (by decide)) (Nat.le_refl _) (fit "vsub_3" 327680 (by decide))

#axiomsClean stepOriginal14At
#axiomsClean stepOriginal14
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

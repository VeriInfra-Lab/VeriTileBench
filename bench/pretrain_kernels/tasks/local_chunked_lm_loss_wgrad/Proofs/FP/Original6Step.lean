import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original6
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal6At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vto_copy_1") (fit : rows ≤ 320) (capacity : rows ≤ b "vmax_1_index") :
    ∃ t, WriteStep (model rest) b (widthOriginal6 rows).surfaceBody "vmax_1_index" rows s t := by
  let next := runOriginal6 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal6 rest rows s b r0 fit capacity⟩,
    frameOriginal6 rest rows s⟩

theorem stepOriginal6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original6.surfaceBody "vmax_1_index" 320 s t := by
  rw [←widthOriginal6_exact]
  exact stepOriginal6At rest b 320 s (fit "vto_copy_1" 327680 (by decide)) (Nat.le_refl _) (fit "vmax_1_index" 320 (by decide))

#axiomsClean stepOriginal6At
#axiomsClean stepOriginal6
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original22
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal22At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vneg_1") (fit : rows ≤ 320) (capacity : rows ≤ b "vscatter_add") :
    ∃ t, WriteStep (model rest) b (widthOriginal22 rows).surfaceBody "vscatter_add" rows s t := by
  let next := runOriginal22 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal22 rest rows s b r0 fit capacity⟩,
    frameOriginal22 rest rows s⟩

theorem stepOriginal22 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original22.surfaceBody "vscatter_add" 320 s t := by
  rw [←widthOriginal22_exact]
  exact stepOriginal22At rest b 320 s (fit "vneg_1" 320 (by decide)) (Nat.le_refl _) (fit "vscatter_add" 320 (by decide))

#axiomsClean stepOriginal22At
#axiomsClean stepOriginal22
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original29
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal29At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vscatter") (fit : rows ≤ 327680) (capacity : rows ≤ b "vadd_4") :
    ∃ t, WriteStep (model rest) b (widthOriginal29 rows).surfaceBody "vadd_4" rows s t := by
  let next := runOriginal29 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal29 rest rows s b r0 fit capacity⟩,
    frameOriginal29 rest rows s⟩

theorem stepOriginal29 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original29.surfaceBody "vadd_4" 327680 s t := by
  rw [←widthOriginal29_exact]
  exact stepOriginal29At rest b 327680 s (fit "vscatter" 327680 (by decide)) (Nat.le_refl _) (fit "vadd_4" 327680 (by decide))

#axiomsClean stepOriginal29At
#axiomsClean stepOriginal29
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

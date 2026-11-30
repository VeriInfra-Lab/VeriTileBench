import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original21
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal21At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vneg_3") (fit : rows ≤ 327680) (capacity : rows ≤ b "vneg_4") :
    ∃ t, WriteStep (model rest) b (widthOriginal21 rows).surfaceBody "vneg_4" rows s t := by
  let next := runOriginal21 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal21 rest rows s b r0 fit capacity⟩,
    frameOriginal21 rest rows s⟩

theorem stepOriginal21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original21.surfaceBody "vneg_4" 327680 s t := by
  rw [←widthOriginal21_exact]
  exact stepOriginal21At rest b 327680 s (fit "vneg_3" 327680 (by decide)) (Nat.le_refl _) (fit "vneg_4" 327680 (by decide))

#axiomsClean stepOriginal21At
#axiomsClean stepOriginal21
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original30
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal30At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vadd_4") (r1 : 320 ≤ b "vmax_1_index") (r2 : 320 ≤ b "vadd_3") (fit : rows ≤ 327680) (capacity : rows ≤ b "vscatter_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal30 rows).surfaceBody "vscatter_1" rows s t := by
  let next := runOriginal30 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal30 rest rows s b r0 r1 r2 fit capacity⟩,
    frameOriginal30 rest rows s⟩

theorem stepOriginal30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original30.surfaceBody "vscatter_1" 327680 s t := by
  rw [←widthOriginal30_exact]
  exact stepOriginal30At rest b 327680 s (fit "vadd_4" 327680 (by decide)) (fit "vmax_1_index" 320 (by decide)) (fit "vadd_3" 320 (by decide)) (Nat.le_refl _) (fit "vscatter_1" 327680 (by decide))

#axiomsClean stepOriginal30At
#axiomsClean stepOriginal30
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

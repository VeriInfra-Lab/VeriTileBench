import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original31
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal31At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vscatter_1") (fit : rows ≤ 327680) (capacity : rows ≤ b "vto_copy_3") :
    ∃ t, WriteStep (model rest) b (widthOriginal31 rows).surfaceBody "vto_copy_3" rows s t := by
  let next := runOriginal31 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal31 rest rows s b r0 fit capacity⟩,
    frameOriginal31 rest rows s⟩

theorem stepOriginal31 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original31.surfaceBody "vto_copy_3" 327680 s t := by
  rw [←widthOriginal31_exact]
  exact stepOriginal31At rest b 327680 s (fit "vscatter_1" 327680 (by decide)) (Nat.le_refl _) (fit "vto_copy_3" 327680 (by decide))

#axiomsClean stepOriginal31At
#axiomsClean stepOriginal31
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

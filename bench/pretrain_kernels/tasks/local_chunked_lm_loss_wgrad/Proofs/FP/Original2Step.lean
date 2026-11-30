import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal2At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vgt") (fit : rows ≤ 320) (capacity : rows ≤ b "vto_copy") :
    ∃ t, WriteStep (model rest) b (widthOriginal2 rows).surfaceBody "vto_copy" rows s t := by
  let next := runOriginal2 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal2 rest rows s b r0 fit capacity⟩,
    frameOriginal2 rest rows s⟩

theorem stepOriginal2 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original2.surfaceBody "vto_copy" 320 s t := by
  rw [←widthOriginal2_exact]
  exact stepOriginal2At rest b 320 s (fit "vgt" 320 (by decide)) (Nat.le_refl _) (fit "vto_copy" 320 (by decide))

#axiomsClean stepOriginal2At
#axiomsClean stepOriginal2
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

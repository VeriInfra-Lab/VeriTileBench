import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original24
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal24At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vscatter_add") (r1 : 320 ≤ b "vgather_1") (fit : rows ≤ 320) (capacity : rows ≤ b "vadd_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal24 rows).surfaceBody "vadd_1" rows s t := by
  let next := runOriginal24 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal24 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal24 rest rows s⟩

theorem stepOriginal24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original24.surfaceBody "vadd_1" 320 s t := by
  rw [←widthOriginal24_exact]
  exact stepOriginal24At rest b 320 s (fit "vscatter_add" 320 (by decide)) (fit "vgather_1" 320 (by decide)) (Nat.le_refl _) (fit "vadd_1" 320 (by decide))

#axiomsClean stepOriginal24At
#axiomsClean stepOriginal24
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

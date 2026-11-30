import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original27
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal27At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vscatter") (r1 : 320 ≤ b "vmax_1_index") (fit : rows ≤ 320) (capacity : rows ≤ b "vgather_2") :
    ∃ t, WriteStep (model rest) b (widthOriginal27 rows).surfaceBody "vgather_2" rows s t := by
  let next := runOriginal27 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal27 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal27 rest rows s⟩

theorem stepOriginal27 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original27.surfaceBody "vgather_2" 320 s t := by
  rw [←widthOriginal27_exact]
  exact stepOriginal27At rest b 320 s (fit "vscatter" 327680 (by decide)) (fit "vmax_1_index" 320 (by decide)) (Nat.le_refl _) (fit "vgather_2" 320 (by decide))

#axiomsClean stepOriginal27At
#axiomsClean stepOriginal27
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

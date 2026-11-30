import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original23
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal23At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vneg_4") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 320) (capacity : rows ≤ b "vgather_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal23 rows).surfaceBody "vgather_1" rows s t := by
  let next := runOriginal23 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal23 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal23 rest rows s⟩

theorem stepOriginal23 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original23.surfaceBody "vgather_1" 320 s t := by
  rw [←widthOriginal23_exact]
  exact stepOriginal23At rest b 320 s (fit "vneg_4" 327680 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "vgather_1" 320 (by decide))

#axiomsClean stepOriginal23At
#axiomsClean stepOriginal23
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

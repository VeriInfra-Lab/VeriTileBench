import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original12
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal12At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vgather") (r1 : 320 ≤ b "vmax_1_value") (fit : rows ≤ 320) (capacity : rows ≤ b "vsub_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal12 rows).surfaceBody "vsub_1" rows s t := by
  let next := runOriginal12 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal12 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal12 rest rows s⟩

theorem stepOriginal12 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original12.surfaceBody "vsub_1" 320 s t := by
  rw [←widthOriginal12_exact]
  exact stepOriginal12At rest b 320 s (fit "vgather" 320 (by decide)) (fit "vmax_1_value" 320 (by decide)) (Nat.le_refl _) (fit "vsub_1" 320 (by decide))

#axiomsClean stepOriginal12At
#axiomsClean stepOriginal12
end
end VeriTile.Triton.FP.ChunkedLM

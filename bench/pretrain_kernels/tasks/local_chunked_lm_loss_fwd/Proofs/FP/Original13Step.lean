import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original13
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal13At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vsub_1") (r1 : 320 ≤ b "vlog") (fit : rows ≤ 320) (capacity : rows ≤ b "vsub_2") :
    ∃ t, WriteStep (model rest) b (widthOriginal13 rows).surfaceBody "vsub_2" rows s t := by
  let next := runOriginal13 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal13 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal13 rest rows s⟩

theorem stepOriginal13 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original13.surfaceBody "vsub_2" 320 s t := by
  rw [←widthOriginal13_exact]
  exact stepOriginal13At rest b 320 s (fit "vsub_1" 320 (by decide)) (fit "vlog" 320 (by decide)) (Nat.le_refl _) (fit "vsub_2" 320 (by decide))

#axiomsClean stepOriginal13At
#axiomsClean stepOriginal13
end
end VeriTile.Triton.FP.ChunkedLM

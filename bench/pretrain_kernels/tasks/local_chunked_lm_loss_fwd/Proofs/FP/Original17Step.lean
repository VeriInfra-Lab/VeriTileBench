import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original17
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal17At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "vsum_2") (fit : rows ≤ 1) (capacity : 1 ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthOriginal17 rows).surfaceBody "out" 1 s t := by
  let next := runOriginal17 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal17 rest rows s b r0 fit capacity⟩,
    frameOriginal17 rest rows s⟩

theorem stepOriginal17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original17.surfaceBody "out" 1 s t := by
  rw [←widthOriginal17_exact]
  exact stepOriginal17At rest b 1 s (fit "vsum_2" 1 (by decide)) (Nat.le_refl _) (fit "out" 1 (by decide))

#axiomsClean stepOriginal17At
#axiomsClean stepOriginal17
end
end VeriTile.Triton.FP.ChunkedLM

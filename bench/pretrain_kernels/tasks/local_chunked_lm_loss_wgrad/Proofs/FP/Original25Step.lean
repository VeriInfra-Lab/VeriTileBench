import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original25
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal25At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vneg_4") (fit : rows ≤ 327680) (capacity : rows ≤ b "vadd_2") :
    ∃ t, WriteStep (model rest) b (widthOriginal25 rows).surfaceBody "vadd_2" rows s t := by
  let next := runOriginal25 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal25 rest rows s b r0 fit capacity⟩,
    frameOriginal25 rest rows s⟩

theorem stepOriginal25 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original25.surfaceBody "vadd_2" 327680 s t := by
  rw [←widthOriginal25_exact]
  exact stepOriginal25At rest b 327680 s (fit "vneg_4" 327680 (by decide)) (Nat.le_refl _) (fit "vadd_2" 327680 (by decide))

#axiomsClean stepOriginal25At
#axiomsClean stepOriginal25
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

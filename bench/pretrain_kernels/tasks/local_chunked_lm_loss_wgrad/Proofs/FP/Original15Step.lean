import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original15
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal15At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vsub_3") (fit : rows ≤ 327680) (capacity : rows ≤ b "vexp_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal15 rows).surfaceBody "vexp_1" rows s t := by
  let next := runOriginal15 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal15 rest rows s b r0 fit capacity⟩,
    frameOriginal15 rest rows s⟩

theorem stepOriginal15 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original15.surfaceBody "vexp_1" 327680 s t := by
  rw [←widthOriginal15_exact]
  exact stepOriginal15At rest b 327680 s (fit "vsub_3" 327680 (by decide)) (Nat.le_refl _) (fit "vexp_1" 327680 (by decide))

#axiomsClean stepOriginal15At
#axiomsClean stepOriginal15
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

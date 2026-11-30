import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original26
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal26At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vadd_2") (r1 : 320 ≤ b "parameter1") (r2 : 320 ≤ b "vadd_1") (fit : rows ≤ 327680) (capacity : rows ≤ b "vscatter") :
    ∃ t, WriteStep (model rest) b (widthOriginal26 rows).surfaceBody "vscatter" rows s t := by
  let next := runOriginal26 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal26 rest rows s b r0 r1 r2 fit capacity⟩,
    frameOriginal26 rest rows s⟩

theorem stepOriginal26 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original26.surfaceBody "vscatter" 327680 s t := by
  rw [←widthOriginal26_exact]
  exact stepOriginal26At rest b 327680 s (fit "vadd_2" 327680 (by decide)) (fit "parameter1" 320 (by decide)) (fit "vadd_1" 320 (by decide)) (Nat.le_refl _) (fit "vscatter" 327680 (by decide))

#axiomsClean stepOriginal26At
#axiomsClean stepOriginal26
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

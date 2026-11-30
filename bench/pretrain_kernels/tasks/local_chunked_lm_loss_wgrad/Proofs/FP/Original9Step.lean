import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original9
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal9At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 327680 ≤ b "vexp") (fit : rows ≤ 320) (capacity : rows ≤ b "vsum_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal9 rows).surfaceBody "vsum_1" rows s t := by
  let next := runOriginal9 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal9 rest rows s b r0 fit capacity⟩,
    frameOriginal9 rest rows s⟩

theorem stepOriginal9 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original9.surfaceBody "vsum_1" 320 s t := by
  rw [←widthOriginal9_exact]
  exact stepOriginal9At rest b 320 s (fit "vexp" 327680 (by decide)) (Nat.le_refl _) (fit "vsum_1" 320 (by decide))

#axiomsClean stepOriginal9At
#axiomsClean stepOriginal9
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

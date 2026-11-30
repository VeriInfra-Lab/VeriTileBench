import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original16
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal16At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vneg_2") (r1 : 320 ≤ b "vsum_1") (fit : rows ≤ 320) (capacity : rows ≤ b "vdiv") :
    ∃ t, WriteStep (model rest) b (widthOriginal16 rows).surfaceBody "vdiv" rows s t := by
  let next := runOriginal16 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal16 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal16 rest rows s⟩

theorem stepOriginal16 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original16.surfaceBody "vdiv" 320 s t := by
  rw [←widthOriginal16_exact]
  exact stepOriginal16At rest b 320 s (fit "vneg_2" 320 (by decide)) (fit "vsum_1" 320 (by decide)) (Nat.le_refl _) (fit "vdiv" 320 (by decide))

#axiomsClean stepOriginal16At
#axiomsClean stepOriginal16
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

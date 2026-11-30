import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original28
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal28At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vgather_2") (r1 : 320 ≤ b "vadd") (fit : rows ≤ 320) (capacity : rows ≤ b "vadd_3") :
    ∃ t, WriteStep (model rest) b (widthOriginal28 rows).surfaceBody "vadd_3" rows s t := by
  let next := runOriginal28 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal28 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal28 rest rows s⟩

theorem stepOriginal28 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original28.surfaceBody "vadd_3" 320 s t := by
  rw [←widthOriginal28_exact]
  exact stepOriginal28At rest b 320 s (fit "vgather_2" 320 (by decide)) (fit "vadd" 320 (by decide)) (Nat.le_refl _) (fit "vadd_3" 320 (by decide))

#axiomsClean stepOriginal28At
#axiomsClean stepOriginal28
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

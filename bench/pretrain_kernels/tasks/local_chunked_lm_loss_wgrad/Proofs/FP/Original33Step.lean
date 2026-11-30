import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original33
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal33At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "vmm_1") (fit : rows ≤ 65536) (capacity : rows ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthOriginal33 rows).surfaceBody "out" rows s t := by
  let next := runOriginal33 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal33 rest rows s b r0 fit capacity⟩,
    frameOriginal33 rest rows s⟩

theorem stepOriginal33 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original33.surfaceBody "out" 65536 s t := by
  rw [←widthOriginal33_exact]
  exact stepOriginal33At rest b 65536 s (fit "vmm_1" 65536 (by decide)) (Nat.le_refl _) (fit "out" 65536 (by decide))

#axiomsClean stepOriginal33At
#axiomsClean stepOriginal33
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

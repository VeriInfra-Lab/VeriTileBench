import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original17
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal17At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "vdiv") (r1 : 327680 ≤ b "vexp_1") (fit : rows ≤ 327680) (capacity : rows ≤ b "vmul_3") :
    ∃ t, WriteStep (model rest) b (widthOriginal17 rows).surfaceBody "vmul_3" rows s t := by
  let next := runOriginal17 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal17 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal17 rest rows s⟩

theorem stepOriginal17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original17.surfaceBody "vmul_3" 327680 s t := by
  rw [←widthOriginal17_exact]
  exact stepOriginal17At rest b 327680 s (fit "vdiv" 320 (by decide)) (fit "vexp_1" 327680 (by decide)) (Nat.le_refl _) (fit "vmul_3" 327680 (by decide))

#axiomsClean stepOriginal17At
#axiomsClean stepOriginal17
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

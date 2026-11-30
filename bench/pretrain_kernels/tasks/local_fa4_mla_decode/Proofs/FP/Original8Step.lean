import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original8
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal8At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 16384 ≤ b "vbmm_1") (fit : rows ≤ 16384) (capacity : rows ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthOriginal8 rows).surfaceBody "out" rows s t := by
  let next := runOriginal8 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal8 rest rows s b r0 fit capacity⟩,
    frameOriginal8 rest rows s⟩

theorem stepOriginal8 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original8.surfaceBody "out" 16384 s t := by
  rw [←widthOriginal8_exact]
  exact stepOriginal8At rest b 16384 s (fit "vbmm_1" 16384 (by decide)) (Nat.le_refl _) (fit "out" 16384 (by decide))

#axiomsClean stepOriginal8At
#axiomsClean stepOriginal8
end
end VeriTile.Triton.FP.FA4MLA.Decode

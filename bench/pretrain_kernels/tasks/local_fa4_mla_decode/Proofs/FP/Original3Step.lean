import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original3
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal3At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 8192 ≤ b "vbmm") (fit : rows ≤ 8192) (capacity : rows ≤ b "vmul") :
    ∃ t, WriteStep (model rest) b (widthOriginal3 rows).surfaceBody "vmul" rows s t := by
  let next := runOriginal3 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal3 rest rows s b r0 fit capacity⟩,
    frameOriginal3 rest rows s⟩

theorem stepOriginal3 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original3.surfaceBody "vmul" 8192 s t := by
  rw [←widthOriginal3_exact]
  exact stepOriginal3At rest b 8192 s (fit "vbmm" 8192 (by decide)) (Nat.le_refl _) (fit "vmul" 8192 (by decide))

#axiomsClean stepOriginal3At
#axiomsClean stepOriginal3
end
end VeriTile.Triton.FP.FA4MLA.Decode

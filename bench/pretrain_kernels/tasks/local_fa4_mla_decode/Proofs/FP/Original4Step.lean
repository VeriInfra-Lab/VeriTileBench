import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original4
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal4At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 8192 ≤ b "vmul") (fit : rows ≤ 8192) (capacity : rows ≤ b "vto_copy") :
    ∃ t, WriteStep (model rest) b (widthOriginal4 rows).surfaceBody "vto_copy" rows s t := by
  let next := runOriginal4 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal4 rest rows s b r0 fit capacity⟩,
    frameOriginal4 rest rows s⟩

theorem stepOriginal4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original4.surfaceBody "vto_copy" 8192 s t := by
  rw [←widthOriginal4_exact]
  exact stepOriginal4At rest b 8192 s (fit "vmul" 8192 (by decide)) (Nat.le_refl _) (fit "vto_copy" 8192 (by decide))

#axiomsClean stepOriginal4At
#axiomsClean stepOriginal4
end
end VeriTile.Triton.FP.FA4MLA.Decode

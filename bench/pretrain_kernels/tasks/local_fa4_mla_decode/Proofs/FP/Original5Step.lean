import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original5
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal5At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 8192 ≤ b "vto_copy") (fit : rows ≤ 8192) (capacity : rows ≤ b "vsoftmax") :
    ∃ t, WriteStep (model rest) b (widthOriginal5 rows).surfaceBody "vsoftmax" rows s t := by
  let next := runOriginal5 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal5 rest rows s b r0 fit capacity⟩,
    frameOriginal5 rest rows s⟩

theorem stepOriginal5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original5.surfaceBody "vsoftmax" 8192 s t := by
  rw [←widthOriginal5_exact]
  exact stepOriginal5At rest b 8192 s (fit "vto_copy" 8192 (by decide)) (Nat.le_refl _) (fit "vsoftmax" 8192 (by decide))

#axiomsClean stepOriginal5At
#axiomsClean stepOriginal5
end
end VeriTile.Triton.FP.FA4MLA.Decode

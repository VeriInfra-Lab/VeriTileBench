import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original5
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal5At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 262144 ≤ b "vbmm") (fit : rows ≤ 262144) (capacity : rows ≤ b "vmul") :
    ∃ t, WriteStep (model rest) b (widthOriginal5 rows).surfaceBody "vmul" rows s t := by
  let next := runOriginal5 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal5 rest rows s b r0 fit capacity⟩,
    frameOriginal5 rest rows s⟩

theorem stepOriginal5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original5.surfaceBody "vmul" 262144 s t := by
  rw [←widthOriginal5_exact]
  exact stepOriginal5At rest b 262144 s (fit "vbmm" 262144 (by decide)) (Nat.le_refl _) (fit "vmul" 262144 (by decide))

#axiomsClean stepOriginal5At
#axiomsClean stepOriginal5
end
end VeriTile.Triton.FP.FA4MLA.Prefill

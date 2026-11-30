import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original6
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal6At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 262144 ≤ b "vmul") (r1 : 32768 ≤ b "vmasked_fill") (fit : rows ≤ 262144) (capacity : rows ≤ b "vadd") :
    ∃ t, WriteStep (model rest) b (widthOriginal6 rows).surfaceBody "vadd" rows s t := by
  let next := runOriginal6 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal6 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal6 rest rows s⟩

theorem stepOriginal6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original6.surfaceBody "vadd" 262144 s t := by
  rw [←widthOriginal6_exact]
  exact stepOriginal6At rest b 262144 s (fit "vmul" 262144 (by decide)) (fit "vmasked_fill" 32768 (by decide)) (Nat.le_refl _) (fit "vadd" 262144 (by decide))

#axiomsClean stepOriginal6At
#axiomsClean stepOriginal6
end
end VeriTile.Triton.FP.FA4MLA.Prefill

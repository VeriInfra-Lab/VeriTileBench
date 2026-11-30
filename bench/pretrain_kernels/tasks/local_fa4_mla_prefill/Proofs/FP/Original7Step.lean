import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original7
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal7At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 262144 ≤ b "vadd") (fit : rows ≤ 262144) (capacity : rows ≤ b "vto_copy") :
    ∃ t, WriteStep (model rest) b (widthOriginal7 rows).surfaceBody "vto_copy" rows s t := by
  let next := runOriginal7 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal7 rest rows s b r0 fit capacity⟩,
    frameOriginal7 rest rows s⟩

theorem stepOriginal7 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original7.surfaceBody "vto_copy" 262144 s t := by
  rw [←widthOriginal7_exact]
  exact stepOriginal7At rest b 262144 s (fit "vadd" 262144 (by decide)) (Nat.le_refl _) (fit "vto_copy" 262144 (by decide))

#axiomsClean stepOriginal7At
#axiomsClean stepOriginal7
end
end VeriTile.Triton.FP.FA4MLA.Prefill

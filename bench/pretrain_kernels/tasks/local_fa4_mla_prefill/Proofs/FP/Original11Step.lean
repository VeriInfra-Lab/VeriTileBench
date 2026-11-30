import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original11
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal11At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1048576 ≤ b "vbmm_1") (fit : rows ≤ 1048576) (capacity : rows ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthOriginal11 rows).surfaceBody "out" rows s t := by
  let next := runOriginal11 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal11 rest rows s b r0 fit capacity⟩,
    frameOriginal11 rest rows s⟩

theorem stepOriginal11 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original11.surfaceBody "out" 1048576 s t := by
  rw [←widthOriginal11_exact]
  exact stepOriginal11At rest b 1048576 s (fit "vbmm_1" 1048576 (by decide)) (Nat.le_refl _) (fit "out" 1048576 (by decide))

#axiomsClean stepOriginal11At
#axiomsClean stepOriginal11
end
end VeriTile.Triton.FP.FA4MLA.Prefill

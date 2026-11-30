import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original2
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal2At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
     (fit : rows ≤ 16384) (capacity : rows ≤ b "vtriu") :
    ∃ t, WriteStep (model rest) b (widthOriginal2 rows).surfaceBody "vtriu" rows s t := by
  let next := runOriginal2 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal2 rest rows s b  fit capacity⟩,
    frameOriginal2 rest rows s⟩

theorem stepOriginal2 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original2.surfaceBody "vtriu" 16384 s t := by
  rw [←widthOriginal2_exact]
  exact stepOriginal2At rest b 16384 s  (Nat.le_refl _) (fit "vtriu" 16384 (by decide))

#axiomsClean stepOriginal2At
#axiomsClean stepOriginal2
end
end VeriTile.Triton.FP.FA4MLA.Prefill

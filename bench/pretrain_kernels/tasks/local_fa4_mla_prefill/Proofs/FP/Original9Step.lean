import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original9
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal9At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 262144 ≤ b "vsoftmax") (fit : rows ≤ 262144) (capacity : rows ≤ b "vto_copy_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal9 rows).surfaceBody "vto_copy_1" rows s t := by
  let next := runOriginal9 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal9 rest rows s b r0 fit capacity⟩,
    frameOriginal9 rest rows s⟩

theorem stepOriginal9 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original9.surfaceBody "vto_copy_1" 262144 s t := by
  rw [←widthOriginal9_exact]
  exact stepOriginal9At rest b 262144 s (fit "vsoftmax" 262144 (by decide)) (Nat.le_refl _) (fit "vto_copy_1" 262144 (by decide))

#axiomsClean stepOriginal9At
#axiomsClean stepOriginal9
end
end VeriTile.Triton.FP.FA4MLA.Prefill

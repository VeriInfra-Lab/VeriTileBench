import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original0
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal0At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "input0") (r1 : 1048576 ≤ b "input2") (fit : rows ≤ 1179648) (capacity : rows ≤ b "vcat") :
    ∃ t, WriteStep (model rest) b (widthOriginal0 rows).surfaceBody "vcat" rows s t := by
  let next := runOriginal0 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal0 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal0 rest rows s⟩

theorem stepOriginal0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original0.surfaceBody "vcat" 1179648 s t := by
  rw [←widthOriginal0_exact]
  exact stepOriginal0At rest b 1179648 s (fit "input0" 131072 (by decide)) (fit "input2" 1048576 (by decide)) (Nat.le_refl _) (fit "vcat" 1179648 (by decide))

#axiomsClean stepOriginal0At
#axiomsClean stepOriginal0
end
end VeriTile.Triton.FP.FA4MLA.Prefill

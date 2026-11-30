import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original1
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepOriginal1At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "input1") (r1 : 524288 ≤ b "input3") (fit : rows ≤ 589824) (capacity : rows ≤ b "vcat_1") :
    ∃ t, WriteStep (model rest) b (widthOriginal1 rows).surfaceBody "vcat_1" rows s t := by
  let next := runOriginal1 rest rows s
  exact ⟨next.val,⟨next.property,safeOriginal1 rest rows s b r0 r1 fit capacity⟩,
    frameOriginal1 rest rows s⟩

theorem stepOriginal1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b original1.surfaceBody "vcat_1" 589824 s t := by
  rw [←widthOriginal1_exact]
  exact stepOriginal1At rest b 589824 s (fit "input1" 65536 (by decide)) (fit "input3" 524288 (by decide)) (Nat.le_refl _) (fit "vcat_1" 589824 (by decide))

#axiomsClean stepOriginal1At
#axiomsClean stepOriginal1
end
end VeriTile.Triton.FP.FA4MLA.Decode

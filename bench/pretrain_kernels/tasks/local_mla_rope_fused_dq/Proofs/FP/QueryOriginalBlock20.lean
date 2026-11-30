import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal20
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal21
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal22
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal23
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def originalBlock20 :=
  original20.surfaceBody ++ original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody

theorem run_original_block20 (rest : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b originalBlock20 s t ∧ t.mem "input0" 0=s.mem "input0" 0 := by
  let t20 := runOriginal20 rest 12288 s
  have trace20 : Trace (model rest) b original20.surfaceBody s t20.val := by
    rw [←widthOriginal20_exact]
    exact ⟨t20.property,safeOriginal20 rest 12288 s b (fits "vmul_15" 12288 (by decide)) (fits "vmul_18" 12288 (by decide)) (by decide) (fits "vadd_3" 12288 (by decide))⟩
  let t21 := runOriginal21 rest 24576 t20.val
  have trace21 : Trace (model rest) b original21.surfaceBody t20.val t21.val := by
    rw [←widthOriginal21_exact]
    exact ⟨t21.property,safeOriginal21 rest 24576 t20.val b (fits "vadd_2" 12288 (by decide)) (by decide) (fits "vslice_backward" 24576 (by decide))⟩
  let t22 := runOriginal22 rest 24576 t21.val
  have trace22 : Trace (model rest) b original22.surfaceBody t21.val t22.val := by
    rw [←widthOriginal22_exact]
    exact ⟨t22.property,safeOriginal22 rest 24576 t21.val b (fits "vadd_3" 12288 (by decide)) (by decide) (fits "vslice_backward_1" 24576 (by decide))⟩
  let t23 := runOriginal23 rest 24576 t22.val
  have trace23 : Trace (model rest) b original23.surfaceBody t22.val t23.val := by
    rw [←widthOriginal23_exact]
    exact ⟨t23.property,safeOriginal23 rest 24576 t22.val b (fits "vslice_backward" 24576 (by decide)) (fits "vslice_backward_1" 24576 (by decide)) (by decide) (fits "vadd_4" 24576 (by decide))⟩
  refine ⟨t23.val,trace20.concat (trace21.concat (trace22.concat (trace23))),?_⟩
  rw [frameOriginal23 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal22 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal21 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal20 _ _ _ "input0" 0 (Or.inl (by decide))]

#axiomsClean run_original_block20

end
end VeriTile.Triton.FP.MLARotary.QueryGradient

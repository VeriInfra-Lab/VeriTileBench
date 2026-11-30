import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal15
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal16
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def originalBlock14 :=
  original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody

theorem run_original_block14 (rest : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b originalBlock14 s t ∧ t.mem "input0" 0=s.mem "input0" 0 := by
  let t14 := runOriginal14 rest 12288 s
  have trace14 : Trace (model rest) b original14.surfaceBody s t14.val := by
    rw [←widthOriginal14_exact]
    exact ⟨t14.property,safeOriginal14 rest 12288 s b (fits "input0" 196608 (by decide)) (fits "vto_copy_6" 1024 (by decide)) (by decide) (fits "vmul_15" 12288 (by decide))⟩
  let t15 := runOriginal15 rest 12288 t14.val
  have trace15 : Trace (model rest) b original15.surfaceBody t14.val t15.val := by
    rw [←widthOriginal15_exact]
    exact ⟨t15.property,safeOriginal15 rest 12288 t14.val b (fits "input0" 196608 (by decide)) (fits "vto_copy_5" 1024 (by decide)) (by decide) (fits "vmul_16" 12288 (by decide))⟩
  let t16 := runOriginal16 rest 12288 t15.val
  have trace16 : Trace (model rest) b original16.surfaceBody t15.val t16.val := by
    rw [←widthOriginal16_exact]
    exact ⟨t16.property,safeOriginal16 rest 12288 t15.val b (fits "input0" 196608 (by decide)) (by decide) (fits "vneg" 12288 (by decide))⟩
  refine ⟨t16.val,trace14.concat (trace15.concat (trace16)),?_⟩
  rw [frameOriginal16 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal15 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal14 _ _ _ "input0" 0 (Or.inl (by decide))]

#axiomsClean run_original_block14

end
end VeriTile.Triton.FP.MLARotary.QueryGradient

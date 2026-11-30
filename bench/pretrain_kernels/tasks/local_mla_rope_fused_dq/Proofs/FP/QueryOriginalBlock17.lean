import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal17
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal18
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal19
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def originalBlock17 :=
  original17.surfaceBody ++ original18.surfaceBody ++ original19.surfaceBody

theorem run_original_block17 (rest : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b originalBlock17 s t ∧ t.mem "input0" 0=s.mem "input0" 0 := by
  let t17 := runOriginal17 rest 12288 s
  have trace17 : Trace (model rest) b original17.surfaceBody s t17.val := by
    rw [←widthOriginal17_exact]
    exact ⟨t17.property,safeOriginal17 rest 12288 s b (fits "vneg" 12288 (by decide)) (fits "vto_copy_6" 1024 (by decide)) (by decide) (fits "vmul_17" 12288 (by decide))⟩
  let t18 := runOriginal18 rest 12288 t17.val
  have trace18 : Trace (model rest) b original18.surfaceBody t17.val t18.val := by
    rw [←widthOriginal18_exact]
    exact ⟨t18.property,safeOriginal18 rest 12288 t17.val b (fits "vmul_16" 12288 (by decide)) (fits "vmul_17" 12288 (by decide)) (by decide) (fits "vadd_2" 12288 (by decide))⟩
  let t19 := runOriginal19 rest 12288 t18.val
  have trace19 : Trace (model rest) b original19.surfaceBody t18.val t19.val := by
    rw [←widthOriginal19_exact]
    exact ⟨t19.property,safeOriginal19 rest 12288 t18.val b (fits "input0" 196608 (by decide)) (fits "vto_copy_5" 1024 (by decide)) (by decide) (fits "vmul_18" 12288 (by decide))⟩
  refine ⟨t19.val,trace17.concat (trace18.concat (trace19)),?_⟩
  rw [frameOriginal19 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal18 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameOriginal17 _ _ _ "input0" 0 (Or.inl (by decide))]

#axiomsClean run_original_block17

end
end VeriTile.Triton.FP.MLARotary.QueryGradient

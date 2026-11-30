import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryObservations
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000
open VeriTile.Triton.FP.MLARotary.Prefix (selected)

def originalSuffix : List ComputeStmt :=
    original24.surfaceBody ++ original25.surfaceBody

attribute [local irreducible] runOriginal24 runOriginal25 in
theorem original_suffix (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word)
    (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ t, Trace (model (selected oracle)) b originalSuffix s t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  let rest := selected oracle
  let t24 := runOriginal24 rest 73728 s
  have trace24 : Trace (model rest) b original24.surfaceBody s t24.val := by
    rw [←widthOriginal24_exact]
    exact ⟨t24.property,safeOriginal24 rest 73728 s b (fits "input0" 196608 (by decide)) (fits "vadd_4" 24576 (by decide)) (by decide) (fits "vcat_8" 73728 (by decide))⟩
  let t25 := runOriginal25 rest 73728 t24.val
  have trace25 : Trace (model rest) b original25.surfaceBody t24.val t25.val := by
    rw [←widthOriginal25_exact]
    exact ⟨t25.property,safeOriginal25 rest 73728 t24.val b (fits "vcat_8" 73728 (by decide)) (by decide) (fits "out" 73728 (by decide))⟩
  refine ⟨t25.val,trace24.concat (trace25),?_⟩
  have joined : t24.val.mem "vcat_8" 0=Cell.mk .bf16 (store16 minus16) :=
    original_join rest 73728 (by decide) s input
  exact original_publish rest 73728 (by decide) t24.val joined

#axiomsClean original_suffix

end
end VeriTile.Triton.FP.MLARotary.QueryGradient

import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixExecution
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.IO
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def regions : List (RegionName × Nat) := [
  (("input0":RegionName),196608),
  (("vto_copy":RegionName),4),
  (("vdiv":RegionName),4),
  (("vpow_1":RegionName),4),
  (("vreciprocal":RegionName),4),
  (("vmul":RegionName),4),
  (("vto_copy_4":RegionName),128),
  (("vbmm":RegionName),512),
  (("vcat_2":RegionName),1024),
  (("vcos_1":RegionName),1024),
  (("vmul_5":RegionName),1024),
  (("vsin_1":RegionName),1024),
  (("vmul_6":RegionName),1024),
  (("vto_copy_5":RegionName),1024),
  (("vto_copy_6":RegionName),1024),
  (("vmul_15":RegionName),12288),
  (("vmul_16":RegionName),12288),
  (("vneg":RegionName),12288),
  (("vmul_17":RegionName),12288),
  (("vadd_2":RegionName),12288),
  (("vmul_18":RegionName),12288),
  (("vadd_3":RegionName),12288),
  (("vslice_backward":RegionName),24576),
  (("vslice_backward_1":RegionName),24576),
  (("vadd_4":RegionName),24576),
  (("vcat_8":RegionName),73728),
  (("candidate_vto_copy":RegionName),4),
  (("candidate_vdiv":RegionName),4),
  (("candidate_vpow_1":RegionName),4),
  (("candidate_vreciprocal":RegionName),4),
  (("candidate_vmul":RegionName),4),
  (("candidate_vmul_1":RegionName),512),
  (("candidate_vcat":RegionName),1024),
  (("candidate_vcos":RegionName),1024),
  (("candidate_vmul_2":RegionName),1024),
  (("candidate_vto_copy_1":RegionName),1024),
  (("candidate_vcat_1":RegionName),1024),
  (("candidate_vsin":RegionName),1024),
  (("candidate_vmul_3":RegionName),1024),
  (("candidate_vto_copy_2":RegionName),1024),
  (("candidate_vmul_13":RegionName),12288),
  (("candidate_vmul_14":RegionName),12288),
  (("candidate_vneg":RegionName),12288),
  (("candidate_vmul_15":RegionName),12288),
  (("candidate_vadd_2":RegionName),12288),
  (("candidate_vmul_16":RegionName),12288),
  (("candidate_vadd_3":RegionName),12288),
  (("candidate_vslice_backward":RegionName),24576),
  (("candidate_vslice_backward_1":RegionName),24576),
  (("candidate_vadd_4":RegionName),24576),
  (("candidate_vslice_backward_2":RegionName),73728),
  (("candidate_vslice_backward_3":RegionName),73728),
  (("candidate_vadd_5":RegionName),73728),
  (("out":RegionName),73728)]

def Caps (b : RegionName→Nat) : Prop :=
  ∀ (r : RegionName) (n : Nat), (r,n)∈regions → n≤b r

open VeriTile.Triton.FP.MLARotary.Prefix (PrefixBounds frequencyRegions
  originalTrigRegions candidateTrigRegions) in
theorem prefix_bounds (b : RegionName→Nat) (fits : Caps b) : PrefixBounds b := by
  constructor
  · intro p member
    simp only [frequencyRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h <;> subst p <;> exact fits _ _ (by decide)
  · intro p member
    simp only [frequencyRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h <;> subst p <;> exact fits _ _ (by decide)
  · exact fits _ _ (by decide)
  · exact fits _ _ (by decide)
  · exact fits _ _ (by decide)
  · intro r member
    simp only [originalTrigRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h <;> subst r <;> exact fits _ _ (by decide)
  · intro r member
    simp only [candidateTrigRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h|h <;> subst r <;> exact fits _ _ (by decide)

#axiomsClean prefix_bounds

end
end VeriTile.Triton.FP.MLARotary.QueryGradient

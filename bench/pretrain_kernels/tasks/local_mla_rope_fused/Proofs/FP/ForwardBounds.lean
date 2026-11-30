import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixExecution
import bench.pretrain_kernels.tasks.local_mla_rope_fused.IO
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def regions : List (RegionName × Nat) := [
  (("input0":RegionName),73728),
  (("input1":RegionName),98304),
  (("input2":RegionName),2048),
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
  (("vmul_7":RegionName),12288),
  (("vmul_8":RegionName),12288),
  (("vsub":RegionName),12288),
  (("vmul_9":RegionName),12288),
  (("vmul_10":RegionName),12288),
  (("vadd":RegionName),12288),
  (("vcat_3":RegionName),24576),
  (("vmul_11":RegionName),1024),
  (("vmul_12":RegionName),1024),
  (("vsub_1":RegionName),1024),
  (("vmul_13":RegionName),1024),
  (("vmul_14":RegionName),1024),
  (("vadd_1":RegionName),1024),
  (("vcat_4":RegionName),2048),
  (("vcat_5":RegionName),73728),
  (("vcat_6":RegionName),73728),
  (("vcat_7":RegionName),196608),
  (("out":RegionName),196608),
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
  (("candidate_vmul_5":RegionName),12288),
  (("candidate_vmul_6":RegionName),12288),
  (("candidate_vsub":RegionName),12288),
  (("candidate_vmul_7":RegionName),12288),
  (("candidate_vmul_8":RegionName),12288),
  (("candidate_vadd":RegionName),12288),
  (("candidate_vcat_2":RegionName),24576),
  (("candidate_vcat_3":RegionName),73728),
  (("candidate_vmul_9":RegionName),1024),
  (("candidate_vmul_10":RegionName),1024),
  (("candidate_vsub_1":RegionName),1024),
  (("candidate_vmul_11":RegionName),1024),
  (("candidate_vmul_12":RegionName),1024),
  (("candidate_vadd_1":RegionName),1024),
  (("candidate_vcat_4":RegionName),2048),
  (("candidate_vcat_5":RegionName),73728),
  (("candidate_vcat_6":RegionName),196608)]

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
end VeriTile.Triton.FP.MLARotary.Forward

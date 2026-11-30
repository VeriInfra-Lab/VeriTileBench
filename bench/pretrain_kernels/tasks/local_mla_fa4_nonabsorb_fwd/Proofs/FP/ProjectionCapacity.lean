import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample

namespace VeriTile.Triton.FP.NonAbsorbWideScore

open VeriTile Triton

set_option maxRecDepth 18000

/-- Capacity of the projection stages before the mask or sink is prepared. -/
def projectionPorts : List (RegionName × Nat) :=
  [(("candidate_vadd" : RegionName),256),
    (("candidate_vadd_1" : RegionName),256),
    (("candidate_vmul" : RegionName),131072),
    (("candidate_vmul_1" : RegionName),256),
    (("candidate_vmul_2" : RegionName),393216),
    (("candidate_vmul_3" : RegionName),163840),
    (("candidate_vmul_4" : RegionName),256),
    (("candidate_vmul_5" : RegionName),524288),
    (("candidate_vmul_6" : RegionName),524288),
    (("candidate_vto_copy" : RegionName),131072),
    (("candidate_vto_copy_1" : RegionName),256),
    (("candidate_vto_copy_2" : RegionName),393216),
    (("candidate_vto_copy_3" : RegionName),163840),
    (("candidate_vto_copy_4" : RegionName),256),
    (("candidate_vto_copy_5" : RegionName),524288),
    (("candidate_vto_copy_6" : RegionName),524288),
    (("parameter0" : RegionName),131072),
    (("parameter1" : RegionName),256),
    (("parameter2" : RegionName),393216),
    (("parameter3" : RegionName),163840),
    (("parameter4" : RegionName),256),
    (("parameter5" : RegionName),524288),
    (("parameter6" : RegionName),524288),
    (("vadd" : RegionName),256),
    (("vadd_1" : RegionName),256),
    (("vmul" : RegionName),131072),
    (("vmul_1" : RegionName),256),
    (("vmul_2" : RegionName),393216),
    (("vmul_3" : RegionName),163840),
    (("vmul_4" : RegionName),256),
    (("vmul_5" : RegionName),524288),
    (("vmul_6" : RegionName),524288),
    (("vto_copy" : RegionName),131072),
    (("vto_copy_1" : RegionName),256),
    (("vto_copy_2" : RegionName),393216),
    (("vto_copy_3" : RegionName),163840),
    (("vto_copy_4" : RegionName),256),
    (("vto_copy_5" : RegionName),524288),
    (("vto_copy_6" : RegionName),524288)]

def ProjectionFits (limits : RegionName → Nat) : Prop :=
  ∀ r n, (r,n) ∈ projectionPorts → n ≤ limits r

private theorem projection_ports_declared :
    projectionPorts.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
  decide +kernel

theorem projection_fits {limits : RegionName → Nat} (fits : Fits limits) : ProjectionFits limits :=
  fun r n member => fits r n
    (of_decide_eq_true (List.all_eq_true.mp projection_ports_declared (r,n) member))

#axiomsClean projection_fits
end VeriTile.Triton.FP.NonAbsorbWideScore

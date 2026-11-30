import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample

namespace VeriTile.Triton.FP.NonAbsorbWideScore

open VeriTile Triton
set_option maxRecDepth 18000

def originalTailPorts : List (RegionName × Nat) :=
  [("vmm_1",393216),
   ("vcat",131072),
   ("vcat_2",393216),
   ("vmm_3",524288),
   ("vcat_1",16384),
   ("vcat_3",393216),
   ("vbmm",262144),
   ("vmul_19",262144),
   ("vmasked_fill",32768),
   ("vadd_6",262144),
   ("vto_copy_20",262144),
   ("vsoftmax",262144),
   ("vto_copy_21",262144),
   ("vbmm_1",262144),
   ("vto_copy_6",524288),
   ("vmm_4",131072),
   ("out",131072)]

def OriginalTailFits (cap : RegionName → Nat) : Prop :=
  ∀ r n, (r,n) ∈ originalTailPorts → n ≤ cap r

private theorem original_tail_ports_declared :
    originalTailPorts.all (fun port => decide (port ∈ regionSizes)) = Bool.true := by
  decide +kernel

theorem original_tail_fits {cap : RegionName → Nat} (given : Fits cap) :
    OriginalTailFits cap :=
  fun r n listed => given r n
    (of_decide_eq_true (List.all_eq_true.mp original_tail_ports_declared (r,n) listed))

#axiomsClean original_tail_fits

end VeriTile.Triton.FP.NonAbsorbWideScore

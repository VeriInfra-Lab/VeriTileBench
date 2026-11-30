import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.IO
namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.MLARotary.QueryGradient (regions Caps)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def bounds (r : RegionName) : Nat :=
  if r∈(IO.FP.io Word).buffers then
    if r="input0" then 196608 else
    if r="out" then 73728 else
    if r="vto_copy" then 4 else
    if r="vdiv" then 4 else
    if r="vpow_1" then 4 else
    if r="vreciprocal" then 4 else
    if r="vmul" then 4 else
    if r="vto_copy_4" then 128 else
    if r="vbmm" then 512 else
    if r="vcat_2" then 1024 else
    if r="vcos_1" then 1024 else
    if r="vmul_5" then 1024 else
    if r="vsin_1" then 1024 else
    if r="vmul_6" then 1024 else
    if r="vto_copy_5" then 1024 else
    if r="vto_copy_6" then 1024 else
    if r="vmul_15" then 12288 else
    if r="vmul_16" then 12288 else
    if r="vneg" then 12288 else
    if r="vmul_17" then 12288 else
    if r="vadd_2" then 12288 else
    if r="vmul_18" then 12288 else
    if r="vadd_3" then 12288 else
    if r="vslice_backward" then 24576 else
    if r="vslice_backward_1" then 24576 else
    if r="vadd_4" then 24576 else
    if r="vcat_8" then 73728 else
    if r="candidate_vto_copy" then 4 else
    if r="candidate_vdiv" then 4 else
    if r="candidate_vpow_1" then 4 else
    if r="candidate_vreciprocal" then 4 else
    if r="candidate_vmul" then 4 else
    if r="candidate_vmul_1" then 512 else
    if r="candidate_vcat" then 1024 else
    if r="candidate_vcos" then 1024 else
    if r="candidate_vmul_2" then 1024 else
    if r="candidate_vto_copy_1" then 1024 else
    if r="candidate_vcat_1" then 1024 else
    if r="candidate_vsin" then 1024 else
    if r="candidate_vmul_3" then 1024 else
    if r="candidate_vto_copy_2" then 1024 else
    if r="candidate_vmul_13" then 12288 else
    if r="candidate_vmul_14" then 12288 else
    if r="candidate_vneg" then 12288 else
    if r="candidate_vmul_15" then 12288 else
    if r="candidate_vadd_2" then 12288 else
    if r="candidate_vmul_16" then 12288 else
    if r="candidate_vadd_3" then 12288 else
    if r="candidate_vslice_backward" then 24576 else
    if r="candidate_vslice_backward_1" then 24576 else
    if r="candidate_vadd_4" then 24576 else
    if r="candidate_vslice_backward_2" then 73728 else
    if r="candidate_vslice_backward_3" then 73728 else
    if r="candidate_vadd_5" then 73728 else
    0
  else 0

theorem caps : Caps bounds := by
  intro r n listed
  simp only [regions,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    cases h <;> decide +kernel

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with
    mem := fun r i=>Cell.mk .bf16 (store16 (if r="input0" ∧ i=0 then minus16 else plus16))}

def vals : (IO.FP.io Word).Inputs := by
  intro i
  have zero : i=(0 : Fin 1) := Fin.eq_zero i
  subst i
  change TileIndex [196608] → FP.Structural.Value Word .bf16
  exact fun lane=>store16 (if lane.1.val=0 then minus16 else plus16)

theorem first_input : sample.mem "input0" 0=Cell.mk .bf16 (store16 minus16) := rfl

theorem typed : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  have zero : i=(0 : Fin 1) := Fin.eq_zero i
  subst i
  change TileIndex [196608] at j
  change sample.mem "input0" (TileShape.linearIndex [196608] j)=
    Cell.mk .bf16 (store16 (if j.1.val=0 then minus16 else plus16))
  simp [sample,TileShape.linearIndex,TileShape.product]

theorem bounded : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r away
    simp only [bounds,if_neg away]
  · intro i j _
    have zero : i=(0 : Fin 1) := Fin.eq_zero i
    subst i
    change TileIndex [196608] at j
    change TileShape.linearIndex [196608] j<bounds "input0"
    simpa only [show bounds "input0"=196608 by decide +kernel,
      TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro o j _
    have zero : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [73728] at j
    change TileShape.linearIndex [73728] j<bounds "out"
    simpa only [show bounds "out"=73728 by decide +kernel,
      TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro k j _
    fin_cases k
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "vto_copy"
      simpa only [show bounds "vto_copy"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "vdiv"
      simpa only [show bounds "vdiv"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "vpow_1"
      simpa only [show bounds "vpow_1"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "vreciprocal"
      simpa only [show bounds "vreciprocal"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "vmul"
      simpa only [show bounds "vmul"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "vto_copy_4"
      simpa only [show bounds "vto_copy_4"=128 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j<bounds "vbmm"
      simpa only [show bounds "vbmm"=512 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vcat_2"
      simpa only [show bounds "vcat_2"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vcos_1"
      simpa only [show bounds "vcos_1"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vmul_5"
      simpa only [show bounds "vmul_5"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vsin_1"
      simpa only [show bounds "vsin_1"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vmul_6"
      simpa only [show bounds "vmul_6"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vto_copy_5"
      simpa only [show bounds "vto_copy_5"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "vto_copy_6"
      simpa only [show bounds "vto_copy_6"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vmul_15"
      simpa only [show bounds "vmul_15"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vmul_16"
      simpa only [show bounds "vmul_16"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vneg"
      simpa only [show bounds "vneg"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vmul_17"
      simpa only [show bounds "vmul_17"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vadd_2"
      simpa only [show bounds "vadd_2"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vmul_18"
      simpa only [show bounds "vmul_18"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "vadd_3"
      simpa only [show bounds "vadd_3"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [24576] at j
      change TileShape.linearIndex [24576] j<bounds "vslice_backward"
      simpa only [show bounds "vslice_backward"=24576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [24576] at j
      change TileShape.linearIndex [24576] j<bounds "vslice_backward_1"
      simpa only [show bounds "vslice_backward_1"=24576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [24576] at j
      change TileShape.linearIndex [24576] j<bounds "vadd_4"
      simpa only [show bounds "vadd_4"=24576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [73728] at j
      change TileShape.linearIndex [73728] j<bounds "vcat_8"
      simpa only [show bounds "vcat_8"=73728 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "candidate_vto_copy"
      simpa only [show bounds "candidate_vto_copy"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "candidate_vdiv"
      simpa only [show bounds "candidate_vdiv"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "candidate_vpow_1"
      simpa only [show bounds "candidate_vpow_1"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "candidate_vreciprocal"
      simpa only [show bounds "candidate_vreciprocal"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j<bounds "candidate_vmul"
      simpa only [show bounds "candidate_vmul"=4 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j<bounds "candidate_vmul_1"
      simpa only [show bounds "candidate_vmul_1"=512 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vcat"
      simpa only [show bounds "candidate_vcat"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vcos"
      simpa only [show bounds "candidate_vcos"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vmul_2"
      simpa only [show bounds "candidate_vmul_2"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vto_copy_1"
      simpa only [show bounds "candidate_vto_copy_1"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vcat_1"
      simpa only [show bounds "candidate_vcat_1"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vsin"
      simpa only [show bounds "candidate_vsin"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vmul_3"
      simpa only [show bounds "candidate_vmul_3"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1024] at j
      change TileShape.linearIndex [1024] j<bounds "candidate_vto_copy_2"
      simpa only [show bounds "candidate_vto_copy_2"=1024 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vmul_13"
      simpa only [show bounds "candidate_vmul_13"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vmul_14"
      simpa only [show bounds "candidate_vmul_14"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vneg"
      simpa only [show bounds "candidate_vneg"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vmul_15"
      simpa only [show bounds "candidate_vmul_15"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vadd_2"
      simpa only [show bounds "candidate_vadd_2"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vmul_16"
      simpa only [show bounds "candidate_vmul_16"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [12288] at j
      change TileShape.linearIndex [12288] j<bounds "candidate_vadd_3"
      simpa only [show bounds "candidate_vadd_3"=12288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [24576] at j
      change TileShape.linearIndex [24576] j<bounds "candidate_vslice_backward"
      simpa only [show bounds "candidate_vslice_backward"=24576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [24576] at j
      change TileShape.linearIndex [24576] j<bounds "candidate_vslice_backward_1"
      simpa only [show bounds "candidate_vslice_backward_1"=24576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [24576] at j
      change TileShape.linearIndex [24576] j<bounds "candidate_vadd_4"
      simpa only [show bounds "candidate_vadd_4"=24576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [73728] at j
      change TileShape.linearIndex [73728] j<bounds "candidate_vslice_backward_2"
      simpa only [show bounds "candidate_vslice_backward_2"=73728 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [73728] at j
      change TileShape.linearIndex [73728] j<bounds "candidate_vslice_backward_3"
      simpa only [show bounds "candidate_vslice_backward_3"=73728 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [73728] at j
      change TileShape.linearIndex [73728] j<bounds "candidate_vadd_5"
      simpa only [show bounds "candidate_vadd_5"=73728 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

#axiomsClean caps
#axiomsClean typed
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.FPWitness

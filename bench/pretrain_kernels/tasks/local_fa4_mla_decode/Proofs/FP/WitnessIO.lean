import bench.pretrain_kernels.tasks.local_fa4_mla_decode.IO
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_fa4_mla_decode.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.FA4MLA.Decode (queryLane keyLane)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000

def inputValue (r : RegionName) (i : Nat) : Word :=
  store16 (if r="input0" then queryLane (i%64) else if r="input1" then keyLane (i%64) else plus16)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with
    mem := fun r i => Cell.mk .bf16 (inputValue r i)}

def vals : (IO.FP.io Word).Inputs :=
  Fin.cases (fun j=>inputValue "input0" j.1.val)
    (Fin.cases (fun j=>inputValue "input1" j.1.val)
      (Fin.cases (fun j=>inputValue "input2" j.1.val)
        (Fin.cases (fun j=>inputValue "input3" j.1.val) (fun i=>Fin.elim0 i))))

def bounds (r : RegionName) : Nat :=
  if r∈(IO.FP.io Word).buffers then
    if r="input0" then 2048 else
    if r="input1" then 65536 else
    if r="input2" then 16384 else
    if r="input3" then 524288 else
    if r="out" then 16384 else
    if r="vcat" then 18432 else
    if r="vcat_1" then 589824 else
    if r="vbmm" then 8192 else
    if r="vmul" then 8192 else
    if r="vto_copy" then 8192 else
    if r="vsoftmax" then 8192 else
    if r="vto_copy_1" then 8192 else
    if r="vbmm_1" then 16384 else
    if r="candidate_vto_copy" then 512 else
    if r="candidate_vto_copy_1" then 16384 else
    if r="candidate_vbmm" then 2048 else
    if r="candidate_vto_copy_2" then 4096 else
    if r="candidate_vto_copy_3" then 131072 else
    if r="candidate_vbmm_1" then 2048 else
    if r="candidate_vadd" then 2048 else
    if r="candidate_vmul" then 2048 else
    if r="candidate_vadd_1" then 1 else
    if r="candidate_vsub" then 1 else
    if r="candidate_vgt" then 256 else
    if r="candidate_vmasked_fill" then 2048 else
    if r="candidate_vsoftmax" then 2048 else
    if r="candidate_vto_copy_4" then 2048 else
    if r="candidate_vmm" then 4096 else
    if r="candidate_vto_copy_5" then 512 else
    if r="candidate_vto_copy_6" then 16384 else
    if r="candidate_vbmm_2" then 2048 else
    if r="candidate_vto_copy_7" then 4096 else
    if r="candidate_vto_copy_8" then 131072 else
    if r="candidate_vbmm_3" then 2048 else
    if r="candidate_vadd_2" then 2048 else
    if r="candidate_vmul_1" then 2048 else
    if r="candidate_vadd_3" then 1 else
    if r="candidate_vsub_1" then 1 else
    if r="candidate_vgt_1" then 256 else
    if r="candidate_vmasked_fill_1" then 2048 else
    if r="candidate_vsoftmax_1" then 2048 else
    if r="candidate_vto_copy_9" then 2048 else
    if r="candidate_vmm_1" then 4096 else
    if r="candidate_vto_copy_10" then 512 else
    if r="candidate_vto_copy_11" then 16384 else
    if r="candidate_vbmm_4" then 2048 else
    if r="candidate_vto_copy_12" then 4096 else
    if r="candidate_vto_copy_13" then 131072 else
    if r="candidate_vbmm_5" then 2048 else
    if r="candidate_vadd_4" then 2048 else
    if r="candidate_vmul_2" then 2048 else
    if r="candidate_vadd_5" then 1 else
    if r="candidate_vsub_2" then 1 else
    if r="candidate_vgt_2" then 256 else
    if r="candidate_vmasked_fill_2" then 2048 else
    if r="candidate_vsoftmax_2" then 2048 else
    if r="candidate_vto_copy_14" then 2048 else
    if r="candidate_vmm_2" then 4096 else
    if r="candidate_vto_copy_15" then 512 else
    if r="candidate_vto_copy_16" then 16384 else
    if r="candidate_vbmm_6" then 2048 else
    if r="candidate_vto_copy_17" then 4096 else
    if r="candidate_vto_copy_18" then 131072 else
    if r="candidate_vbmm_7" then 2048 else
    if r="candidate_vadd_6" then 2048 else
    if r="candidate_vmul_3" then 2048 else
    if r="candidate_vadd_7" then 1 else
    if r="candidate_vsub_3" then 1 else
    if r="candidate_vgt_3" then 256 else
    if r="candidate_vmasked_fill_3" then 2048 else
    if r="candidate_vsoftmax_3" then 2048 else
    if r="candidate_vto_copy_19" then 2048 else
    if r="candidate_vmm_3" then 4096 else
    if r="candidate_vcat" then 16384 else
    0
  else 0

theorem typed : (IO.FP.io Word).InputCells vals sample := by
  intro slot j _
  fin_cases slot
  · change TileIndex [2048] at j
    change sample.mem "input0" (TileShape.linearIndex [2048] j)=Cell.mk .bf16 (inputValue "input0" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change TileIndex [65536] at j
    change sample.mem "input1" (TileShape.linearIndex [65536] j)=Cell.mk .bf16 (inputValue "input1" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change TileIndex [16384] at j
    change sample.mem "input2" (TileShape.linearIndex [16384] j)=Cell.mk .bf16 (inputValue "input2" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change TileIndex [524288] at j
    change sample.mem "input3" (TileShape.linearIndex [524288] j)=Cell.mk .bf16 (inputValue "input3" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem bounded : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r away
    simp only [bounds,if_neg away]
  · intro slot j _
    fin_cases slot
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "input0"
      simpa only [show bounds "input0" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "input1"
      simpa only [show bounds "input1" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "input2"
      simpa only [show bounds "input2" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j<bounds "input3"
      simpa only [show bounds "input3" = 524288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro slot j _
    fin_cases slot
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "out"
      simpa only [show bounds "out" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro slot j _
    fin_cases slot
    · change TileIndex [18432] at j
      change TileShape.linearIndex [18432] j<bounds "vcat"
      simpa only [show bounds "vcat" = 18432 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [589824] at j
      change TileShape.linearIndex [589824] j<bounds "vcat_1"
      simpa only [show bounds "vcat_1" = 589824 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "vbmm"
      simpa only [show bounds "vbmm" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "vmul"
      simpa only [show bounds "vmul" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "vto_copy"
      simpa only [show bounds "vto_copy" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "vsoftmax"
      simpa only [show bounds "vsoftmax" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "vto_copy_1"
      simpa only [show bounds "vto_copy_1" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "vbmm_1"
      simpa only [show bounds "vbmm_1" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j<bounds "candidate_vto_copy"
      simpa only [show bounds "candidate_vto_copy" = 512 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vto_copy_1"
      simpa only [show bounds "candidate_vto_copy_1" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm"
      simpa only [show bounds "candidate_vbmm" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vto_copy_2"
      simpa only [show bounds "candidate_vto_copy_2" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vto_copy_3"
      simpa only [show bounds "candidate_vto_copy_3" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_1"
      simpa only [show bounds "candidate_vbmm_1" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vadd"
      simpa only [show bounds "candidate_vadd" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmul"
      simpa only [show bounds "candidate_vmul" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_1"
      simpa only [show bounds "candidate_vadd_1" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsub"
      simpa only [show bounds "candidate_vsub" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j<bounds "candidate_vgt"
      simpa only [show bounds "candidate_vgt" = 256 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmasked_fill"
      simpa only [show bounds "candidate_vmasked_fill" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vsoftmax"
      simpa only [show bounds "candidate_vsoftmax" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vto_copy_4"
      simpa only [show bounds "candidate_vto_copy_4" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vmm"
      simpa only [show bounds "candidate_vmm" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j<bounds "candidate_vto_copy_5"
      simpa only [show bounds "candidate_vto_copy_5" = 512 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vto_copy_6"
      simpa only [show bounds "candidate_vto_copy_6" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_2"
      simpa only [show bounds "candidate_vbmm_2" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vto_copy_7"
      simpa only [show bounds "candidate_vto_copy_7" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vto_copy_8"
      simpa only [show bounds "candidate_vto_copy_8" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_3"
      simpa only [show bounds "candidate_vbmm_3" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vadd_2"
      simpa only [show bounds "candidate_vadd_2" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmul_1"
      simpa only [show bounds "candidate_vmul_1" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_3"
      simpa only [show bounds "candidate_vadd_3" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsub_1"
      simpa only [show bounds "candidate_vsub_1" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j<bounds "candidate_vgt_1"
      simpa only [show bounds "candidate_vgt_1" = 256 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmasked_fill_1"
      simpa only [show bounds "candidate_vmasked_fill_1" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vsoftmax_1"
      simpa only [show bounds "candidate_vsoftmax_1" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vto_copy_9"
      simpa only [show bounds "candidate_vto_copy_9" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vmm_1"
      simpa only [show bounds "candidate_vmm_1" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j<bounds "candidate_vto_copy_10"
      simpa only [show bounds "candidate_vto_copy_10" = 512 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vto_copy_11"
      simpa only [show bounds "candidate_vto_copy_11" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_4"
      simpa only [show bounds "candidate_vbmm_4" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vto_copy_12"
      simpa only [show bounds "candidate_vto_copy_12" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vto_copy_13"
      simpa only [show bounds "candidate_vto_copy_13" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_5"
      simpa only [show bounds "candidate_vbmm_5" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vadd_4"
      simpa only [show bounds "candidate_vadd_4" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmul_2"
      simpa only [show bounds "candidate_vmul_2" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_5"
      simpa only [show bounds "candidate_vadd_5" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsub_2"
      simpa only [show bounds "candidate_vsub_2" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j<bounds "candidate_vgt_2"
      simpa only [show bounds "candidate_vgt_2" = 256 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmasked_fill_2"
      simpa only [show bounds "candidate_vmasked_fill_2" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vsoftmax_2"
      simpa only [show bounds "candidate_vsoftmax_2" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vto_copy_14"
      simpa only [show bounds "candidate_vto_copy_14" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vmm_2"
      simpa only [show bounds "candidate_vmm_2" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j<bounds "candidate_vto_copy_15"
      simpa only [show bounds "candidate_vto_copy_15" = 512 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vto_copy_16"
      simpa only [show bounds "candidate_vto_copy_16" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_6"
      simpa only [show bounds "candidate_vbmm_6" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vto_copy_17"
      simpa only [show bounds "candidate_vto_copy_17" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vto_copy_18"
      simpa only [show bounds "candidate_vto_copy_18" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vbmm_7"
      simpa only [show bounds "candidate_vbmm_7" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vadd_6"
      simpa only [show bounds "candidate_vadd_6" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmul_3"
      simpa only [show bounds "candidate_vmul_3" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_7"
      simpa only [show bounds "candidate_vadd_7" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsub_3"
      simpa only [show bounds "candidate_vsub_3" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j<bounds "candidate_vgt_3"
      simpa only [show bounds "candidate_vgt_3" = 256 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vmasked_fill_3"
      simpa only [show bounds "candidate_vmasked_fill_3" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vsoftmax_3"
      simpa only [show bounds "candidate_vsoftmax_3" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j<bounds "candidate_vto_copy_19"
      simpa only [show bounds "candidate_vto_copy_19" = 2048 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [4096] at j
      change TileShape.linearIndex [4096] j<bounds "candidate_vmm_3"
      simpa only [show bounds "candidate_vmm_3" = 4096 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vcat"
      simpa only [show bounds "candidate_vcat" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

#axiomsClean typed
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_fa4_mla_decode.FPWitness

import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.IO
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel

namespace VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.FA4MLA (largest16)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000

def inputValue (r : RegionName) (i : Nat) : Word :=
  store16 (if (r="input0" ∧ i=0) ∨ (r="input1" ∧ i=64) then largest16 else plus16)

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
    if r="input0" then 131072 else
    if r="input1" then 16384 else
    if r="input2" then 1048576 else
    if r="input3" then 131072 else
    if r="out" then 1048576 else
    if r="vcat" then 1179648 else
    if r="vcat_1" then 147456 else
    if r="vtriu" then 16384 else
    if r="vmasked_fill" then 32768 else
    if r="vbmm" then 262144 else
    if r="vmul" then 262144 else
    if r="vadd" then 262144 else
    if r="vto_copy" then 262144 else
    if r="vsoftmax" then 262144 else
    if r="vto_copy_1" then 262144 else
    if r="vbmm_1" then 1048576 else
    if r="candidate_vto_copy" then 65536 else
    if r="candidate_vto_copy_1" then 8192 else
    if r="candidate_vbmm" then 131072 else
    if r="candidate_vto_copy_2" then 524288 else
    if r="candidate_vto_copy_3" then 65536 else
    if r="candidate_vbmm_1" then 131072 else
    if r="candidate_vadd" then 131072 else
    if r="candidate_vmul" then 131072 else
    if r="candidate_vadd_1" then 128 else
    if r="candidate_vsub" then 128 else
    if r="candidate_vgt" then 16384 else
    if r="candidate_vmasked_fill" then 131072 else
    if r="candidate_vsoftmax" then 131072 else
    if r="candidate_vto_copy_4" then 131072 else
    if r="candidate_vmm" then 524288 else
    if r="candidate_vto_copy_5" then 65536 else
    if r="candidate_vto_copy_6" then 8192 else
    if r="candidate_vbmm_2" then 131072 else
    if r="candidate_vto_copy_7" then 524288 else
    if r="candidate_vto_copy_8" then 65536 else
    if r="candidate_vbmm_3" then 131072 else
    if r="candidate_vadd_2" then 131072 else
    if r="candidate_vmul_1" then 131072 else
    if r="candidate_vadd_3" then 128 else
    if r="candidate_vsub_1" then 128 else
    if r="candidate_vgt_1" then 16384 else
    if r="candidate_vmasked_fill_1" then 131072 else
    if r="candidate_vsoftmax_1" then 131072 else
    if r="candidate_vto_copy_9" then 131072 else
    if r="candidate_vmm_1" then 524288 else
    if r="candidate_vcat" then 1048576 else
    0
  else 0

theorem typed : (IO.FP.io Word).InputCells vals sample := by
  intro slot j _
  fin_cases slot
  · change TileIndex [131072] at j
    change sample.mem "input0" (TileShape.linearIndex [131072] j)=Cell.mk .bf16 (inputValue "input0" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change TileIndex [16384] at j
    change sample.mem "input1" (TileShape.linearIndex [16384] j)=Cell.mk .bf16 (inputValue "input1" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change TileIndex [1048576] at j
    change sample.mem "input2" (TileShape.linearIndex [1048576] j)=Cell.mk .bf16 (inputValue "input2" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change TileIndex [131072] at j
    change sample.mem "input3" (TileShape.linearIndex [131072] j)=Cell.mk .bf16 (inputValue "input3" j.1.val)
    simp only [sample,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem bounded : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r away
    simp only [bounds,if_neg away]
  · intro slot j _
    fin_cases slot
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "input0"
      simpa only [show bounds "input0" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "input1"
      simpa only [show bounds "input1" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "input2"
      simpa only [show bounds "input2" = 1048576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "input3"
      simpa only [show bounds "input3" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro slot j _
    fin_cases slot
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "out"
      simpa only [show bounds "out" = 1048576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro slot j _
    fin_cases slot
    · change TileIndex [1179648] at j
      change TileShape.linearIndex [1179648] j<bounds "vcat"
      simpa only [show bounds "vcat" = 1179648 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [147456] at j
      change TileShape.linearIndex [147456] j<bounds "vcat_1"
      simpa only [show bounds "vcat_1" = 147456 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "vtriu"
      simpa only [show bounds "vtriu" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "vmasked_fill"
      simpa only [show bounds "vmasked_fill" = 32768 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "vbmm"
      simpa only [show bounds "vbmm" = 262144 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "vmul"
      simpa only [show bounds "vmul" = 262144 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "vadd"
      simpa only [show bounds "vadd" = 262144 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "vto_copy"
      simpa only [show bounds "vto_copy" = 262144 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "vsoftmax"
      simpa only [show bounds "vsoftmax" = 262144 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j<bounds "vto_copy_1"
      simpa only [show bounds "vto_copy_1" = 262144 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "vbmm_1"
      simpa only [show bounds "vbmm_1" = 1048576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "candidate_vto_copy"
      simpa only [show bounds "candidate_vto_copy" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "candidate_vto_copy_1"
      simpa only [show bounds "candidate_vto_copy_1" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vbmm"
      simpa only [show bounds "candidate_vbmm" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j<bounds "candidate_vto_copy_2"
      simpa only [show bounds "candidate_vto_copy_2" = 524288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "candidate_vto_copy_3"
      simpa only [show bounds "candidate_vto_copy_3" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vbmm_1"
      simpa only [show bounds "candidate_vbmm_1" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vadd"
      simpa only [show bounds "candidate_vadd" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vmul"
      simpa only [show bounds "candidate_vmul" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "candidate_vadd_1"
      simpa only [show bounds "candidate_vadd_1" = 128 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "candidate_vsub"
      simpa only [show bounds "candidate_vsub" = 128 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vgt"
      simpa only [show bounds "candidate_vgt" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vmasked_fill"
      simpa only [show bounds "candidate_vmasked_fill" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vsoftmax"
      simpa only [show bounds "candidate_vsoftmax" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vto_copy_4"
      simpa only [show bounds "candidate_vto_copy_4" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j<bounds "candidate_vmm"
      simpa only [show bounds "candidate_vmm" = 524288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "candidate_vto_copy_5"
      simpa only [show bounds "candidate_vto_copy_5" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j<bounds "candidate_vto_copy_6"
      simpa only [show bounds "candidate_vto_copy_6" = 8192 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vbmm_2"
      simpa only [show bounds "candidate_vbmm_2" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j<bounds "candidate_vto_copy_7"
      simpa only [show bounds "candidate_vto_copy_7" = 524288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "candidate_vto_copy_8"
      simpa only [show bounds "candidate_vto_copy_8" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vbmm_3"
      simpa only [show bounds "candidate_vbmm_3" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vadd_2"
      simpa only [show bounds "candidate_vadd_2" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vmul_1"
      simpa only [show bounds "candidate_vmul_1" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "candidate_vadd_3"
      simpa only [show bounds "candidate_vadd_3" = 128 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [128] at j
      change TileShape.linearIndex [128] j<bounds "candidate_vsub_1"
      simpa only [show bounds "candidate_vsub_1" = 128 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [16384] at j
      change TileShape.linearIndex [16384] j<bounds "candidate_vgt_1"
      simpa only [show bounds "candidate_vgt_1" = 16384 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vmasked_fill_1"
      simpa only [show bounds "candidate_vmasked_fill_1" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vsoftmax_1"
      simpa only [show bounds "candidate_vsoftmax_1" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j<bounds "candidate_vto_copy_9"
      simpa only [show bounds "candidate_vto_copy_9" = 131072 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j<bounds "candidate_vmm_1"
      simpa only [show bounds "candidate_vmm_1" = 524288 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1048576] at j
      change TileShape.linearIndex [1048576] j<bounds "candidate_vcat"
      simpa only [show bounds "candidate_vcat" = 1048576 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

#axiomsClean typed
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.FPWitness

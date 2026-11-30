import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.IO
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_fwd.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

def sampleCells (r : RegionName) (_i : Nat) : Cell Word :=
  if r = "parameter1" then (Cell.mk .int (0 : Int))
  else if r = "parameter2" then (Cell.mk .real (store32 one32))
  else Cell.mk .bf16 (store16 plus16)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := sampleCells}

def vals : (IO.FP.io Word).Inputs :=
  Fin.cases (fun _=>store16 plus16)
    (Fin.cases (fun _=>(0:Int)) (Fin.cases (fun _=>store32 one32)
      (Fin.cases (fun _=>store16 plus16) (fun i=>Fin.elim0 i))))

theorem typed : (IO.FP.io Word).InputCells vals sample := by
  intro slot j _
  fin_cases slot <;> rfl

theorem admitted : IO.FP.admissible vals := by
  intro j
  change (0:Int)≤0 ∧ (0:Int)<1024
  decide

def bounds (r : RegionName) : Nat :=
  if r∈(IO.FP.io Word).buffers then
    if r="parameter0" then 65536 else
    if r="parameter1" then 320 else
    if r="parameter2" then 320 else
    if r="input0" then 20480 else
    if r="out" then 1 else
    if r="vmul" then 65536 else
    if r="vgt" then 320 else
    if r="vto_copy" then 320 else
    if r="vmm" then 327680 else
    if r="vto_copy_1" then 327680 else
    if r="vmax_1_value" then 320 else
    if r="vmax_1_index" then 320 else
    if r="vsub" then 327680 else
    if r="vexp" then 327680 else
    if r="vsum_1" then 320 else
    if r="vlog" then 320 else
    if r="vgather" then 320 else
    if r="vsub_1" then 320 else
    if r="vsub_2" then 320 else
    if r="vneg" then 320 else
    if r="vmul_1" then 320 else
    if r="vsum_2" then 1 else
    if r="candidate_vmul" then 65536 else
    if r="candidate_vgt" then 320 else
    if r="candidate_vto_copy" then 320 else
    if r="candidate_vmm" then 98304 else
    if r="candidate_vto_copy_1" then 98304 else
    if r="candidate_vmax_1_value" then 96 else
    if r="candidate_vmax_1_index" then 96 else
    if r="candidate_vsub" then 98304 else
    if r="candidate_vexp" then 98304 else
    if r="candidate_vsum_1" then 96 else
    if r="candidate_vlog" then 96 else
    if r="candidate_vgather" then 96 else
    if r="candidate_vsub_1" then 96 else
    if r="candidate_vsub_2" then 96 else
    if r="candidate_vneg" then 96 else
    if r="candidate_vmul_1" then 96 else
    if r="candidate_vsum_2" then 1 else
    if r="candidate_vadd" then 1 else
    if r="candidate_vmm_1" then 98304 else
    if r="candidate_vto_copy_2" then 98304 else
    if r="candidate_vmax_2_value" then 96 else
    if r="candidate_vmax_2_index" then 96 else
    if r="candidate_vsub_3" then 98304 else
    if r="candidate_vexp_1" then 98304 else
    if r="candidate_vsum_3" then 96 else
    if r="candidate_vlog_1" then 96 else
    if r="candidate_vgather_1" then 96 else
    if r="candidate_vsub_4" then 96 else
    if r="candidate_vsub_5" then 96 else
    if r="candidate_vneg_1" then 96 else
    if r="candidate_vmul_2" then 96 else
    if r="candidate_vsum_4" then 1 else
    if r="candidate_vadd_1" then 1 else
    if r="candidate_vmm_2" then 98304 else
    if r="candidate_vto_copy_3" then 98304 else
    if r="candidate_vmax_3_value" then 96 else
    if r="candidate_vmax_3_index" then 96 else
    if r="candidate_vsub_6" then 98304 else
    if r="candidate_vexp_2" then 98304 else
    if r="candidate_vsum_5" then 96 else
    if r="candidate_vlog_2" then 96 else
    if r="candidate_vgather_2" then 96 else
    if r="candidate_vsub_7" then 96 else
    if r="candidate_vsub_8" then 96 else
    if r="candidate_vneg_2" then 96 else
    if r="candidate_vmul_3" then 96 else
    if r="candidate_vsum_6" then 1 else
    if r="candidate_vadd_2" then 1 else
    if r="candidate_vmm_3" then 32768 else
    if r="candidate_vto_copy_4" then 32768 else
    if r="candidate_vmax_4_value" then 32 else
    if r="candidate_vmax_4_index" then 32 else
    if r="candidate_vsub_9" then 32768 else
    if r="candidate_vexp_3" then 32768 else
    if r="candidate_vsum_7" then 32 else
    if r="candidate_vlog_3" then 32 else
    if r="candidate_vgather_3" then 32 else
    if r="candidate_vsub_10" then 32 else
    if r="candidate_vsub_11" then 32 else
    if r="candidate_vneg_3" then 32 else
    if r="candidate_vmul_4" then 32 else
    if r="candidate_vsum_8" then 1 else
    if r="candidate_vadd_3" then 1 else
    0
  else 0

theorem bounded : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r away
    simp only [bounds,if_neg away]
  · intro slot j _
    fin_cases slot
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "parameter0"
      simpa only [show bounds "parameter0" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "parameter1"
      simpa only [show bounds "parameter1" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "parameter2"
      simpa only [show bounds "parameter2" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [20480] at j
      change TileShape.linearIndex [20480] j<bounds "input0"
      simpa only [show bounds "input0" = 20480 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro slot j _
    fin_cases slot
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "out"
      simpa only [show bounds "out" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · intro slot j _
    fin_cases slot
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "vmul"
      simpa only [show bounds "vmul" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vgt"
      simpa only [show bounds "vgt" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vto_copy"
      simpa only [show bounds "vto_copy" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [327680] at j
      change TileShape.linearIndex [327680] j<bounds "vmm"
      simpa only [show bounds "vmm" = 327680 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [327680] at j
      change TileShape.linearIndex [327680] j<bounds "vto_copy_1"
      simpa only [show bounds "vto_copy_1" = 327680 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vmax_1_value"
      simpa only [show bounds "vmax_1_value" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vmax_1_index"
      simpa only [show bounds "vmax_1_index" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [327680] at j
      change TileShape.linearIndex [327680] j<bounds "vsub"
      simpa only [show bounds "vsub" = 327680 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [327680] at j
      change TileShape.linearIndex [327680] j<bounds "vexp"
      simpa only [show bounds "vexp" = 327680 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vsum_1"
      simpa only [show bounds "vsum_1" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vlog"
      simpa only [show bounds "vlog" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vgather"
      simpa only [show bounds "vgather" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vsub_1"
      simpa only [show bounds "vsub_1" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vsub_2"
      simpa only [show bounds "vsub_2" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vneg"
      simpa only [show bounds "vneg" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "vmul_1"
      simpa only [show bounds "vmul_1" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "vsum_2"
      simpa only [show bounds "vsum_2" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j<bounds "candidate_vmul"
      simpa only [show bounds "candidate_vmul" = 65536 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "candidate_vgt"
      simpa only [show bounds "candidate_vgt" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [320] at j
      change TileShape.linearIndex [320] j<bounds "candidate_vto_copy"
      simpa only [show bounds "candidate_vto_copy" = 320 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vmm"
      simpa only [show bounds "candidate_vmm" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vto_copy_1"
      simpa only [show bounds "candidate_vto_copy_1" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmax_1_value"
      simpa only [show bounds "candidate_vmax_1_value" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmax_1_index"
      simpa only [show bounds "candidate_vmax_1_index" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vsub"
      simpa only [show bounds "candidate_vsub" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vexp"
      simpa only [show bounds "candidate_vexp" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsum_1"
      simpa only [show bounds "candidate_vsum_1" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vlog"
      simpa only [show bounds "candidate_vlog" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vgather"
      simpa only [show bounds "candidate_vgather" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsub_1"
      simpa only [show bounds "candidate_vsub_1" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsub_2"
      simpa only [show bounds "candidate_vsub_2" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vneg"
      simpa only [show bounds "candidate_vneg" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmul_1"
      simpa only [show bounds "candidate_vmul_1" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsum_2"
      simpa only [show bounds "candidate_vsum_2" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd"
      simpa only [show bounds "candidate_vadd" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vmm_1"
      simpa only [show bounds "candidate_vmm_1" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vto_copy_2"
      simpa only [show bounds "candidate_vto_copy_2" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmax_2_value"
      simpa only [show bounds "candidate_vmax_2_value" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmax_2_index"
      simpa only [show bounds "candidate_vmax_2_index" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vsub_3"
      simpa only [show bounds "candidate_vsub_3" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vexp_1"
      simpa only [show bounds "candidate_vexp_1" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsum_3"
      simpa only [show bounds "candidate_vsum_3" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vlog_1"
      simpa only [show bounds "candidate_vlog_1" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vgather_1"
      simpa only [show bounds "candidate_vgather_1" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsub_4"
      simpa only [show bounds "candidate_vsub_4" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsub_5"
      simpa only [show bounds "candidate_vsub_5" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vneg_1"
      simpa only [show bounds "candidate_vneg_1" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmul_2"
      simpa only [show bounds "candidate_vmul_2" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsum_4"
      simpa only [show bounds "candidate_vsum_4" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_1"
      simpa only [show bounds "candidate_vadd_1" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vmm_2"
      simpa only [show bounds "candidate_vmm_2" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vto_copy_3"
      simpa only [show bounds "candidate_vto_copy_3" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmax_3_value"
      simpa only [show bounds "candidate_vmax_3_value" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmax_3_index"
      simpa only [show bounds "candidate_vmax_3_index" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vsub_6"
      simpa only [show bounds "candidate_vsub_6" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [98304] at j
      change TileShape.linearIndex [98304] j<bounds "candidate_vexp_2"
      simpa only [show bounds "candidate_vexp_2" = 98304 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsum_5"
      simpa only [show bounds "candidate_vsum_5" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vlog_2"
      simpa only [show bounds "candidate_vlog_2" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vgather_2"
      simpa only [show bounds "candidate_vgather_2" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsub_7"
      simpa only [show bounds "candidate_vsub_7" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vsub_8"
      simpa only [show bounds "candidate_vsub_8" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vneg_2"
      simpa only [show bounds "candidate_vneg_2" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "candidate_vmul_3"
      simpa only [show bounds "candidate_vmul_3" = 96 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsum_6"
      simpa only [show bounds "candidate_vsum_6" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_2"
      simpa only [show bounds "candidate_vadd_2" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "candidate_vmm_3"
      simpa only [show bounds "candidate_vmm_3" = 32768 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "candidate_vto_copy_4"
      simpa only [show bounds "candidate_vto_copy_4" = 32768 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vmax_4_value"
      simpa only [show bounds "candidate_vmax_4_value" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vmax_4_index"
      simpa only [show bounds "candidate_vmax_4_index" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "candidate_vsub_9"
      simpa only [show bounds "candidate_vsub_9" = 32768 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j<bounds "candidate_vexp_3"
      simpa only [show bounds "candidate_vexp_3" = 32768 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vsum_7"
      simpa only [show bounds "candidate_vsum_7" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vlog_3"
      simpa only [show bounds "candidate_vlog_3" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vgather_3"
      simpa only [show bounds "candidate_vgather_3" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vsub_10"
      simpa only [show bounds "candidate_vsub_10" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vsub_11"
      simpa only [show bounds "candidate_vsub_11" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vneg_3"
      simpa only [show bounds "candidate_vneg_3" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j<bounds "candidate_vmul_4"
      simpa only [show bounds "candidate_vmul_4" = 32 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vsum_8"
      simpa only [show bounds "candidate_vsum_8" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j<bounds "candidate_vadd_3"
      simpa only [show bounds "candidate_vadd_3" = 1 by decide +kernel,
        TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

#axiomsClean typed
#axiomsClean admitted
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_fwd.FPWitness

import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Interface
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Sample

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000

def witnessVals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))
  · exact fun _ => (0:Int)
  · exact fun _ => value32 one32
  · exact fun _ => value16 pos16
  · exact fun _ => value16 neg16

def witnessState : State Carrier where
  mem := fun q _ =>
    if q="parameter0" then labelCell
    else if q="parameter1" then oneCell
    else if q="input0" then posStorage
    else if q="input1" then negStorage
    else Cell.mk .real default
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun dtype _ _ => defaultValue dtype

def witnessBounds (q : RegionName) : Nat :=
  if q∈(interface Carrier).buffers then 262144 else 0

theorem admitted : admissible witnessVals := by
  intro j
  change 0≤(0:Int) ∧ (0:Int)<1024
  decide

theorem witness_typed : (interface Carrier).InputCells witnessVals witnessState := by
  intro i j _
  fin_cases i <;> rfl

theorem seed_sample (job : Invocation Carrier) : SampleInputs (job.initial witnessState) := by
  constructor <;> intro j <;> rw [Invocation.initial_mem] <;> rfl

theorem witness_bounded : (interface Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q forbidden
    exact if_neg forbidden
  · intro i j _
    fin_cases i
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "parameter0"
      have allocated : witnessBounds "parameter0"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "parameter1"
      have allocated : witnessBounds "parameter1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "input0"
      have allocated : witnessBounds "input0"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "input1"
      have allocated : witnessBounds "input1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
  · intro o j _
    have singleton : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [262144] at j
    change TileShape.linearIndex [262144] j < witnessBounds "out"
    have allocated : witnessBounds "out"=262144 := by decide +kernel
    have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
  · intro k j _
    fin_cases k
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vge"
      have allocated : witnessBounds "vge"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vwhere"
      have allocated : witnessBounds "vwhere"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vwhere_1"
      have allocated : witnessBounds "vwhere_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vto_copy"
      have allocated : witnessBounds "vto_copy"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vmax_1_value"
      have allocated : witnessBounds "vmax_1_value"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vmax_1_index"
      have allocated : witnessBounds "vmax_1_index"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vsub"
      have allocated : witnessBounds "vsub"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vexp"
      have allocated : witnessBounds "vexp"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vsum_1"
      have allocated : witnessBounds "vsum_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vto_copy_1"
      have allocated : witnessBounds "vto_copy_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vwhere_3"
      have allocated : witnessBounds "vwhere_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vneg_1"
      have allocated : witnessBounds "vneg_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vneg_2"
      have allocated : witnessBounds "vneg_2"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vsub_3"
      have allocated : witnessBounds "vsub_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vexp_1"
      have allocated : witnessBounds "vexp_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vdiv"
      have allocated : witnessBounds "vdiv"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vmul"
      have allocated : witnessBounds "vmul"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vneg_3"
      have allocated : witnessBounds "vneg_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vsum_2"
      have allocated : witnessBounds "vsum_2"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vadd"
      have allocated : witnessBounds "vadd"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vneg_4"
      have allocated : witnessBounds "vneg_4"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vscatter_add"
      have allocated : witnessBounds "vscatter_add"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vgather_1"
      have allocated : witnessBounds "vgather_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vadd_1"
      have allocated : witnessBounds "vadd_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vadd_2"
      have allocated : witnessBounds "vadd_2"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vscatter"
      have allocated : witnessBounds "vscatter"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vgather_2"
      have allocated : witnessBounds "vgather_2"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vadd_3"
      have allocated : witnessBounds "vadd_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vadd_4"
      have allocated : witnessBounds "vadd_4"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vscatter_1"
      have allocated : witnessBounds "vscatter_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vto_copy_2"
      have allocated : witnessBounds "vto_copy_2"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vge"
      have allocated : witnessBounds "candidate_vge"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vwhere"
      have allocated : witnessBounds "candidate_vwhere"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vto_copy"
      have allocated : witnessBounds "candidate_vto_copy"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vmax_1_value"
      have allocated : witnessBounds "candidate_vmax_1_value"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vmax_1_index"
      have allocated : witnessBounds "candidate_vmax_1_index"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vsub"
      have allocated : witnessBounds "candidate_vsub"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vexp"
      have allocated : witnessBounds "candidate_vexp"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vsum_1"
      have allocated : witnessBounds "candidate_vsum_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vto_copy_1"
      have allocated : witnessBounds "candidate_vto_copy_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vto_copy_2"
      have allocated : witnessBounds "candidate_vto_copy_2"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vsub_3"
      have allocated : witnessBounds "candidate_vsub_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vexp_1"
      have allocated : witnessBounds "candidate_vexp_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vdiv"
      have allocated : witnessBounds "candidate_vdiv"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_veq"
      have allocated : witnessBounds "candidate_veq"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vsub_4"
      have allocated : witnessBounds "candidate_vsub_4"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vwhere_3"
      have allocated : witnessBounds "candidate_vwhere_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vne_1"
      have allocated : witnessBounds "candidate_vne_1"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vmul"
      have allocated : witnessBounds "candidate_vmul"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vwhere_4"
      have allocated : witnessBounds "candidate_vwhere_4"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vto_copy_3"
      have allocated : witnessBounds "candidate_vto_copy_3"=262144 := by decide +kernel
      have lane : j.1.val<262144 := j.1.isLt.trans_le (by decide)
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,allocated] using lane

#axiomsClean witness_bounded
#axiomsClean witness_typed
#axiomsClean admitted
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX

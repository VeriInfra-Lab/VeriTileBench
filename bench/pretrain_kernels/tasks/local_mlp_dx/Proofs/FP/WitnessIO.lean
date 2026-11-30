import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.IO

namespace VeriTile.Bench.PretrainKernels.local_mlp_dx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MLPBackwardDX
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace FPWitness

def vals : (IO.FP.io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))))
  · exact fun j=>value16 (rawGate j.1.val)
  · exact fun j=>value16 (rawUp j.1.val)
  · exact fun j=>value16 (rawDown j.1.val)
  · exact fun j=>value16 (activationInput j.1.val)
  · exact fun j=>value16 (activationInput j.1.val)

theorem inputs : (IO.FP.io Carrier).InputCells vals initialState := by
  intro i j _
  fin_cases i
  · change initialState.mem "parameter0" (TileShape.linearIndex [12582912] j) =
      Cell.mk .bf16 (value16 (rawGate j.1.val))
    simp [initialState,TileShape.linearIndex,TileShape.product]
  · change initialState.mem "parameter1" (TileShape.linearIndex [12582912] j) =
      Cell.mk .bf16 (value16 (rawUp j.1.val))
    simp [initialState,TileShape.linearIndex,TileShape.product]
  · change initialState.mem "parameter2" (TileShape.linearIndex [12582912] j) =
      Cell.mk .bf16 (value16 (rawDown j.1.val))
    simp [initialState,TileShape.linearIndex,TileShape.product]
  · change initialState.mem "input0" (TileShape.linearIndex [524288] j) =
      Cell.mk .bf16 (value16 (activationInput j.1.val))
    simp [initialState,TileShape.linearIndex,TileShape.product]
  · change initialState.mem "input1" (TileShape.linearIndex [524288] j) =
      Cell.mk .bf16 (value16 (activationInput j.1.val))
    simp [initialState,TileShape.linearIndex,TileShape.product]

def bounds (r : RegionName) : Nat :=
  if r ∈ (IO.FP.io Carrier).buffers then
    if r ∈ (["input0", "input1", "vmm_4", "vmm_5", "vadd", "candidate_vmm_3", "out"] : List RegionName) then 524288 else
    if r ∈ (["vmm", "vmm_1", "vto_copy", "vsilu", "vto_copy_1", "vmm_3", "vto_copy_3", "vmul_4", "vmul_5", "vto_copy_4", "vsilu_backward", "vto_copy_5", "candidate_vto_copy", "candidate_vsilu", "candidate_vto_copy_1", "candidate_vmm_2", "candidate_vto_copy_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vto_copy_4", "candidate_vsilu_backward", "candidate_vto_copy_5"] : List RegionName) then 1572864 else
    if r ∈ (["candidate_vmm", "candidate_vcat_1"] : List RegionName) then 3145728 else
    if r ∈ (["parameter0", "parameter1", "parameter2", "vmul", "vmul_1", "vmul_2", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_2"] : List RegionName) then 12582912 else
    if r ∈ (["candidate_vcat"] : List RegionName) then 25165824 else
    0
  else 0

theorem input_bound (i : Fin (IO.FP.io Carrier).inputs.length)
    (j : TileIndex ((IO.FP.io Carrier).inputs[i]).shape) :
    (IO.FP.io Carrier).read i vals j < bounds (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [12582912] j < bounds "parameter0"
    have cap : 12582912≤bounds "parameter0" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "parameter1"
    have cap : 12582912≤bounds "parameter1" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "parameter2"
    have cap : 12582912≤bounds "parameter2" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < bounds "input0"
    have cap : 524288≤bounds "input0" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < bounds "input1"
    have cap : 524288≤bounds "input1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap

theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < bounds (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [524288] j < bounds "out"
    have cap : 524288≤bounds "out" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap

theorem scratch_bound (k : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[k]).shape) :
    (IO.FP.io Carrier).scratchWrite k vals j < bounds (IO.FP.io Carrier).scratch[k].buf := by
  fin_cases k
  · change TileShape.linearIndex [12582912] j < bounds "vmul"
    have cap : 12582912≤bounds "vmul" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "vmul_1"
    have cap : 12582912≤bounds "vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "vmul_2"
    have cap : 12582912≤bounds "vmul_2" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vmm"
    have cap : 1572864≤bounds "vmm" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vmm_1"
    have cap : 1572864≤bounds "vmm_1" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vto_copy"
    have cap : 1572864≤bounds "vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vsilu"
    have cap : 1572864≤bounds "vsilu" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vto_copy_1"
    have cap : 1572864≤bounds "vto_copy_1" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vmm_3"
    have cap : 1572864≤bounds "vmm_3" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vto_copy_3"
    have cap : 1572864≤bounds "vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vmul_4"
    have cap : 1572864≤bounds "vmul_4" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vmul_5"
    have cap : 1572864≤bounds "vmul_5" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vto_copy_4"
    have cap : 1572864≤bounds "vto_copy_4" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vsilu_backward"
    have cap : 1572864≤bounds "vsilu_backward" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "vto_copy_5"
    have cap : 1572864≤bounds "vto_copy_5" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < bounds "vmm_4"
    have cap : 524288≤bounds "vmm_4" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < bounds "vmm_5"
    have cap : 524288≤bounds "vmm_5" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < bounds "vadd"
    have cap : 524288≤bounds "vadd" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "candidate_vmul"
    have cap : 12582912≤bounds "candidate_vmul" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "candidate_vmul_1"
    have cap : 12582912≤bounds "candidate_vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [12582912] j < bounds "candidate_vmul_2"
    have cap : 12582912≤bounds "candidate_vmul_2" := by decide +kernel
    exact (show TileShape.linearIndex [12582912] j<12582912 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [25165824] j < bounds "candidate_vcat"
    have cap : 25165824≤bounds "candidate_vcat" := by decide +kernel
    exact (show TileShape.linearIndex [25165824] j<25165824 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [3145728] j < bounds "candidate_vmm"
    have cap : 3145728≤bounds "candidate_vmm" := by decide +kernel
    exact (show TileShape.linearIndex [3145728] j<3145728 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vto_copy"
    have cap : 1572864≤bounds "candidate_vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vsilu"
    have cap : 1572864≤bounds "candidate_vsilu" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vto_copy_1"
    have cap : 1572864≤bounds "candidate_vto_copy_1" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vmm_2"
    have cap : 1572864≤bounds "candidate_vmm_2" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vto_copy_3"
    have cap : 1572864≤bounds "candidate_vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vmul_4"
    have cap : 1572864≤bounds "candidate_vmul_4" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vmul_5"
    have cap : 1572864≤bounds "candidate_vmul_5" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vto_copy_4"
    have cap : 1572864≤bounds "candidate_vto_copy_4" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vsilu_backward"
    have cap : 1572864≤bounds "candidate_vsilu_backward" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [1572864] j < bounds "candidate_vto_copy_5"
    have cap : 1572864≤bounds "candidate_vto_copy_5" := by decide +kernel
    exact (show TileShape.linearIndex [1572864] j<1572864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [3145728] j < bounds "candidate_vcat_1"
    have cap : 3145728≤bounds "candidate_vcat_1" := by decide +kernel
    exact (show TileShape.linearIndex [3145728] j<3145728 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < bounds "candidate_vmm_3"
    have cap : 524288≤bounds "candidate_vmm_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem in_bounds : (IO.FP.io Carrier).InBounds bounds vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun k j _=>scratch_bound k j⟩
  intro r absent
  unfold bounds
  rw [if_neg absent]

theorem distinct : Cell.mk .bf16 (value16 oldWord) ≠ Cell.mk .bf16 (value16 newWord) := by
  intro same
  have comparable := congrArg (fun cell : Cell Carrier=>(cell.read .bf16).1) same
  exact different.2.2 comparable

#axiomsClean inputs
#axiomsClean in_bounds
#axiomsClean distinct

end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_mlp_dx

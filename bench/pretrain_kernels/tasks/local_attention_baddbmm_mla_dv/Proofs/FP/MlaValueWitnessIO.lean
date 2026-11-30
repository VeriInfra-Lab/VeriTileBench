import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.WitnessState
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dv
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

def vals : (IO.FP.io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun _ => value16 qUniform
  · exact fun _ => value16 kUniform
  · exact fun j => value16 (valueInput j.1.val)

theorem inputs : (IO.FP.io Carrier).InputCells vals witnessState := by
  intro i j _
  fin_cases i
  · rfl
  · rfl
  · change witnessState.mem "input2" (TileShape.linearIndex [131072] j) =
      Cell.mk .bf16 (value16 (valueInput j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]

theorem input_bound (i : Fin (IO.FP.io Carrier).inputs.length)
    (j : TileIndex ((IO.FP.io Carrier).inputs[i]).shape) :
    (IO.FP.io Carrier).read i vals j < valueBounds Bool.true (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [196608] j < valueBounds Bool.true "input0"
    have cap : valueBounds Bool.true "input0" = 196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [196608] j < valueBounds Bool.true "input1"
    have cap : valueBounds Bool.true "input1" = 196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "input2"
    have cap : valueBounds Bool.true "input2" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < valueBounds Bool.true (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "out"
    have cap : valueBounds Bool.true "out" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem scratch_bound (x : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[x]).shape) :
    (IO.FP.io Carrier).scratchWrite x vals j < valueBounds Bool.true (IO.FP.io Carrier).scratch[x].buf := by
  fin_cases x
  · change TileShape.linearIndex [16384] j < valueBounds Bool.true "vtriu"
    have cap : valueBounds Bool.true "vtriu" = 16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [32768] j < valueBounds Bool.true "vmasked_fill"
    have cap : valueBounds Bool.true "vmasked_fill" = 32768 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vbmm"
    have cap : valueBounds Bool.true "vbmm" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vmul"
    have cap : valueBounds Bool.true "vmul" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vadd"
    have cap : valueBounds Bool.true "vadd" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vto_copy"
    have cap : valueBounds Bool.true "vto_copy" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vsoftmax"
    have cap : valueBounds Bool.true "vsoftmax" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vto_copy_1"
    have cap : valueBounds Bool.true "vto_copy_1" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "vbmm_2"
    have cap : valueBounds Bool.true "vbmm_2" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "candidate_vbaddbmm"
    have cap : valueBounds Bool.true "candidate_vbaddbmm" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "candidate_vto_copy"
    have cap : valueBounds Bool.true "candidate_vto_copy" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [16384] j < valueBounds Bool.true "candidate_vtriu"
    have cap : valueBounds Bool.true "candidate_vtriu" = 16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "candidate_vmasked_fill"
    have cap : valueBounds Bool.true "candidate_vmasked_fill" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "candidate_vsoftmax"
    have cap : valueBounds Bool.true "candidate_vsoftmax" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "candidate_vto_copy_1"
    have cap : valueBounds Bool.true "candidate_vto_copy_1" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < valueBounds Bool.true "candidate_vbmm_1"
    have cap : valueBounds Bool.true "candidate_vbmm_1" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem in_bounds : (IO.FP.io Carrier).InBounds (valueBounds Bool.true) vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun x j _=>scratch_bound x j⟩
  intro r absent
  change r ∉ (["input0", "input1", "input2", "out", "vtriu", "vmasked_fill", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vto_copy_1", "vbmm_2", "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vtriu", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vto_copy_1", "candidate_vbmm_1"] : List RegionName) at absent
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩ := absent
  by_cases oldSum : r="vsum_1" <;> by_cases newSum : r="candidate_vsum_1" <;>
    simp [valueBounds,forwardBounds,List.mem_cons,oldSum,newSum,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]


#axiomsClean inputs
#axiomsClean in_bounds
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dv

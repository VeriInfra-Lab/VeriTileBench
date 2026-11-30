import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryWitnessState
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dq
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

def vals : (IO.FP.io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))
  · exact fun _=>value16 qUniform
  · exact fun _=>value16 kUniform
  · exact fun j=>value16 (valueInput j.1.val)
  · exact fun j=>value16 (queryUpstream j.1.val)

theorem inputs : (IO.FP.io Carrier).InputCells vals queryWitnessState := by
  intro i j _
  fin_cases i
  · rfl
  · rfl
  · change queryWitnessState.mem "input2" (TileShape.linearIndex [131072] j) =
      Cell.mk .bf16 (value16 (valueInput j.1.val))
    simp [queryWitnessState,witnessState,TileShape.linearIndex,TileShape.product]
  · change queryWitnessState.mem "input3" (TileShape.linearIndex [131072] j) =
      Cell.mk .bf16 (value16 (queryUpstream j.1.val))
    simp [queryWitnessState,TileShape.linearIndex,TileShape.product]

theorem distinct :
    Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord)) ≠
      Cell.mk .bf16 (value16 zero16) := by
  intro h
  exact QueryGradient.output_difference (congrArg (fun c : Cell Carrier=>(c.read .bf16).1) h)


theorem input_bound (i : Fin (IO.FP.io Carrier).inputs.length)
    (j : TileIndex ((IO.FP.io Carrier).inputs[i]).shape) :
    (IO.FP.io Carrier).read i vals j < keyBounds (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [196608] j < keyBounds "input0"
    have cap : keyBounds "input0"=196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [196608] j < keyBounds "input1"
    have cap : keyBounds "input1"=196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "input2"
    have cap : keyBounds "input2"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "input3"
    have cap : keyBounds "input3"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt


theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < keyBounds (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [196608] j < keyBounds "out"
    have cap : keyBounds "out"=196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt


theorem scratch_bound (x : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[x]).shape) :
    (IO.FP.io Carrier).scratchWrite x vals j < keyBounds (IO.FP.io Carrier).scratch[x].buf := by
  fin_cases x
  · change TileShape.linearIndex [16384] j < keyBounds "vtriu"
    have cap : keyBounds "vtriu"=16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [32768] j < keyBounds "vmasked_fill"
    have cap : keyBounds "vmasked_fill"=32768 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vbmm"
    have cap : keyBounds "vbmm"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vmul"
    have cap : keyBounds "vmul"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vadd"
    have cap : keyBounds "vadd"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vto_copy"
    have cap : keyBounds "vto_copy"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vsoftmax"
    have cap : keyBounds "vsoftmax"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vbmm_2"
    have cap : keyBounds "vbmm_2"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vto_copy_2"
    have cap : keyBounds "vto_copy_2"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vsoftmax_backward_data"
    have cap : keyBounds "vsoftmax_backward_data"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vto_copy_3"
    have cap : keyBounds "vto_copy_3"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "vmul_1"
    have cap : keyBounds "vmul_1"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [196608] j < keyBounds "vbmm_3"
    have cap : keyBounds "vbmm_3"=196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vbaddbmm"
    have cap : keyBounds "candidate_vbaddbmm"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vto_copy"
    have cap : keyBounds "candidate_vto_copy"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [16384] j < keyBounds "candidate_vtriu"
    have cap : keyBounds "candidate_vtriu"=16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vmasked_fill"
    have cap : keyBounds "candidate_vmasked_fill"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vsoftmax"
    have cap : keyBounds "candidate_vsoftmax"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vbmm_1"
    have cap : keyBounds "candidate_vbmm_1"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vto_copy_2"
    have cap : keyBounds "candidate_vto_copy_2"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vsoftmax_backward_data"
    have cap : keyBounds "candidate_vsoftmax_backward_data"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vmasked_fill_1"
    have cap : keyBounds "candidate_vmasked_fill_1"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < keyBounds "candidate_vto_copy_3"
    have cap : keyBounds "candidate_vto_copy_3"=131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [196608] j < keyBounds "candidate_vbmm_2"
    have cap : keyBounds "candidate_vbmm_2"=196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [196608] j < keyBounds "candidate_vmul"
    have cap : keyBounds "candidate_vmul"=196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt


theorem in_bounds : (IO.FP.io Carrier).InBounds (keyBounds) vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun x j _=>scratch_bound x j⟩
  intro r absent
  change r ∉ (["input0", "input1", "input2", "input3", "out", "vtriu", "vmasked_fill", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vbmm_2", "vto_copy_2", "vsoftmax_backward_data", "vto_copy_3", "vmul_1", "vbmm_3", "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vtriu", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vbmm_1", "candidate_vto_copy_2", "candidate_vsoftmax_backward_data", "candidate_vmasked_fill_1", "candidate_vto_copy_3", "candidate_vbmm_2", "candidate_vmul"] : List RegionName) at absent
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩ := absent
  simp [keyBounds,List.mem_cons,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29]


#axiomsClean inputs
#axiomsClean in_bounds
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dq

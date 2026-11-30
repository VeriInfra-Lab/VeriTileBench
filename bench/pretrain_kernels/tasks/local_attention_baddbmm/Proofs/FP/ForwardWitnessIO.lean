import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.WitnessState
import bench.pretrain_kernels.tasks.local_attention_baddbmm.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm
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
  · change witnessState.mem "input2" (TileShape.linearIndex [262144] j) =
      Cell.mk .bf16 (value16 (valueInput j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]

theorem input_bound (i : Fin (IO.FP.io Carrier).inputs.length)
    (j : TileIndex ((IO.FP.io Carrier).inputs[i]).shape) :
    (IO.FP.io Carrier).read i vals j < forwardBounds Bool.false (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "input0"
    have cap : forwardBounds Bool.false "input0" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [262144] j < forwardBounds Bool.false "input1"
    have cap : forwardBounds Bool.false "input1" = 262144 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [262144] j < forwardBounds Bool.false "input2"
    have cap : forwardBounds Bool.false "input2" = 262144 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < forwardBounds Bool.false (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "out"
    have cap : forwardBounds Bool.false "out" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem scratch_bound (x : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[x]).shape) :
    (IO.FP.io Carrier).scratchWrite x vals j < forwardBounds Bool.false (IO.FP.io Carrier).scratch[x].buf := by
  fin_cases x
  · change TileShape.linearIndex [16384] j < forwardBounds Bool.false "vtriu"
    have cap : forwardBounds Bool.false "vtriu" = 16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [32768] j < forwardBounds Bool.false "vmasked_fill"
    have cap : forwardBounds Bool.false "vmasked_fill" = 32768 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vbmm"
    have cap : forwardBounds Bool.false "vbmm" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vmul"
    have cap : forwardBounds Bool.false "vmul" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vadd"
    have cap : forwardBounds Bool.false "vadd" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vto_copy"
    have cap : forwardBounds Bool.false "vto_copy" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vsoftmax"
    have cap : forwardBounds Bool.false "vsoftmax" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vto_copy_1"
    have cap : forwardBounds Bool.false "vto_copy_1" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "vbmm_1"
    have cap : forwardBounds Bool.false "vbmm_1" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "candidate_vbaddbmm"
    have cap : forwardBounds Bool.false "candidate_vbaddbmm" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "candidate_vto_copy"
    have cap : forwardBounds Bool.false "candidate_vto_copy" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [16384] j < forwardBounds Bool.false "candidate_vtriu"
    have cap : forwardBounds Bool.false "candidate_vtriu" = 16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "candidate_vmasked_fill"
    have cap : forwardBounds Bool.false "candidate_vmasked_fill" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "candidate_vsoftmax"
    have cap : forwardBounds Bool.false "candidate_vsoftmax" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "candidate_vto_copy_1"
    have cap : forwardBounds Bool.false "candidate_vto_copy_1" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [524288] j < forwardBounds Bool.false "candidate_vbmm"
    have cap : forwardBounds Bool.false "candidate_vbmm" = 524288 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem in_bounds : (IO.FP.io Carrier).InBounds (forwardBounds Bool.false) vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun x j _=>scratch_bound x j⟩
  intro r absent
  change r ∉ (["input0", "input1", "input2", "out", "vtriu", "vmasked_fill", "vbmm", "vmul",
    "vadd", "vto_copy", "vsoftmax", "vto_copy_1", "vbmm_1", "candidate_vbaddbmm",
    "candidate_vto_copy", "candidate_vtriu", "candidate_vmasked_fill", "candidate_vsoftmax",
    "candidate_vto_copy_1", "candidate_vbmm"] : List RegionName) at absent
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,s,t,u⟩ := absent
  simp [forwardBounds,List.mem_cons,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,s,t,u]

#axiomsClean inputs
#axiomsClean in_bounds
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm

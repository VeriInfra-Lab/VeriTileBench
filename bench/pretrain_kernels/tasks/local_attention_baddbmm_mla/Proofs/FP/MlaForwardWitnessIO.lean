import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.WitnessState
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla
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
    (IO.FP.io Carrier).read i vals j < forwardBounds Bool.true (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [196608] j < forwardBounds Bool.true "input0"
    have cap : forwardBounds Bool.true "input0" = 196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [196608] j < forwardBounds Bool.true "input1"
    have cap : forwardBounds Bool.true "input1" = 196608 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "input2"
    have cap : forwardBounds Bool.true "input2" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < forwardBounds Bool.true (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "out"
    have cap : forwardBounds Bool.true "out" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem scratch_bound (x : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[x]).shape) :
    (IO.FP.io Carrier).scratchWrite x vals j < forwardBounds Bool.true (IO.FP.io Carrier).scratch[x].buf := by
  fin_cases x
  · change TileShape.linearIndex [16384] j < forwardBounds Bool.true "vtriu"
    have cap : forwardBounds Bool.true "vtriu" = 16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [32768] j < forwardBounds Bool.true "vmasked_fill"
    have cap : forwardBounds Bool.true "vmasked_fill" = 32768 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vbmm"
    have cap : forwardBounds Bool.true "vbmm" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vmul"
    have cap : forwardBounds Bool.true "vmul" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vadd"
    have cap : forwardBounds Bool.true "vadd" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vto_copy"
    have cap : forwardBounds Bool.true "vto_copy" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vsoftmax"
    have cap : forwardBounds Bool.true "vsoftmax" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vto_copy_1"
    have cap : forwardBounds Bool.true "vto_copy_1" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "vbmm_1"
    have cap : forwardBounds Bool.true "vbmm_1" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "candidate_vbaddbmm"
    have cap : forwardBounds Bool.true "candidate_vbaddbmm" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "candidate_vto_copy"
    have cap : forwardBounds Bool.true "candidate_vto_copy" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [16384] j < forwardBounds Bool.true "candidate_vtriu"
    have cap : forwardBounds Bool.true "candidate_vtriu" = 16384 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "candidate_vmasked_fill"
    have cap : forwardBounds Bool.true "candidate_vmasked_fill" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "candidate_vsoftmax"
    have cap : forwardBounds Bool.true "candidate_vsoftmax" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "candidate_vto_copy_1"
    have cap : forwardBounds Bool.true "candidate_vto_copy_1" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt
  · change TileShape.linearIndex [131072] j < forwardBounds Bool.true "candidate_vbmm"
    have cap : forwardBounds Bool.true "candidate_vbmm" = 131072 := by decide +kernel
    rw [cap]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt

theorem in_bounds : (IO.FP.io Carrier).InBounds (forwardBounds Bool.true) vals := by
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
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla

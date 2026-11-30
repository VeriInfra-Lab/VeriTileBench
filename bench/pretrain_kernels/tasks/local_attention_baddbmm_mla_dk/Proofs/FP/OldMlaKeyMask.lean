import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardMaskCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardMaskValueCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardMaskRun oldMlaForwardMaskValueRun

theorem oldMlaKey_causal_mask_ready (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (keyBounds)
      (oldMlaForwardMask.surfaceBody ++ oldMlaForwardMaskValue.surfaceBody) s t ∧
      ForwardInputs t ∧
      (∀ (batch : Fin 2) (q j : Fin 128),
        (t.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
          value16 (lowBF16 (Causal.masked q j))) ∧
      KeyInputFrame s t := by
  let M := profile Bool.true rest
  let bounds := keyBounds
  let mask := oldMlaForwardMaskRun 16384 Bool.true rest s
  have maskTrace : Trace M bounds oldMlaForwardMask.surfaceBody s mask.val :=
    ⟨mask.property,oldMlaForwardMask_safe 16384 Bool.true rest s bounds (by decide +kernel)⟩
  let fill := oldMlaForwardMaskValueRun 32768 Bool.true rest mask.val
  have fillTrace : Trace M bounds oldMlaForwardMaskValue.surfaceBody mask.val fill.val :=
    ⟨fill.property,oldMlaForwardMaskValue_safe 32768 Bool.true rest mask.val bounds (by decide +kernel) (by decide +kernel)⟩
  have frame (r : RegionName) (i : Nat) (noMask : r ≠ "vtriu")
      (noFill : r ≠ "vmasked_fill") : fill.val.mem r i=s.mem r i :=
    (oldMlaForwardMaskValue_frame 32768 Bool.true rest mask.val r i (Or.inl noFill)).trans
      (oldMlaForwardMask_frame 16384 Bool.true rest s r i (Or.inl noMask))
  have passed : ForwardInputs fill.val := by
    constructor
    · intro i
      rw [frame "input0" i (by decide) (by decide)]
      exact inputs.query i
    · intro i
      rw [frame "input1" i (by decide) (by decide)]
      exact inputs.key i
    · intro i
      rw [frame "input2" i (by decide) (by decide)]
      exact inputs.value i
  refine ⟨fill.val, ?_, ?_, ?_, ?_⟩
  · exact maskTrace.concat fillTrace
  · exact passed
  · intro batch q j
    have masked : (mask.val.mem "vtriu" (q.val*128+j.val)).read .bool=Causal.masked q j := by
      simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using
        read_cell (oldMlaForwardMask_causal_cell rest s 0 q j)
    exact read_cell (oldMlaForwardMaskValue_causal_cell rest mask.val batch q j masked)
  · intro r input i
    exact frame r i (key_input_ne input (by decide)) (key_input_ne input (by decide))

#axiomsClean oldMlaKey_causal_mask_ready
end
end VeriTile.Triton.FP.BaddbmmMask

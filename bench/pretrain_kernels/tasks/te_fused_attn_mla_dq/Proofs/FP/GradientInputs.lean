import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginalPrefixStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCandidatePrefixStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientSoftmaxStage
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

structure GradientInputs (s : State Carrier) : Prop where
  q : ∀ i, (s.mem "input0" i).read .bf16=value16 (queryInput i)
  k : ∀ i, (s.mem "input1" i).read .bf16=value16 oneBF
  v : ∀ i, (s.mem "input2" i).read .bf16=value16 one16
  upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 zero16

theorem GradientInputs.frame {s t : State Carrier} (inputs : GradientInputs s)
    (frame : ∀ (r : RegionName), (r="input0" ∨ r="input1" ∨ r="input2" ∨ r="input3") →
      ∀ i, t.mem r i=s.mem r i) : GradientInputs t := by
  constructor
  · intro i; rw [frame "input0" (by simp)]; exact inputs.q i
  · intro i; rw [frame "input1" (by simp)]; exact inputs.k i
  · intro i; rw [frame "input2" (by simp)]; exact inputs.v i
  · intro i; rw [frame "input3" (by simp)]; exact inputs.upstream i

structure GradientWidened (s : State Carrier) : Prop where
  q : ∀ i : Fin 196608, (s.mem "candidate_vto_copy" i.val).read .real=
    value32 (FP.cast .fp32 .ieeeValue (queryInput i.val))
  k : ∀ i : Fin 196608, (s.mem "candidate_vto_copy_1" i.val).read .real=
    value32 (FP.cast .fp32 .ieeeValue oneBF)

theorem GradientWidened.frame {s t : State Carrier} (values : GradientWidened s)
    (frame : ∀ (r : RegionName), (r="candidate_vto_copy" ∨ r="candidate_vto_copy_1") →
      ∀ i, t.mem r i=s.mem r i) : GradientWidened t := by
  constructor
  · intro i; rw [frame "candidate_vto_copy" (by simp)]; exact values.q i
  · intro i; rw [frame "candidate_vto_copy_1" (by simp)]; exact values.k i

end
end VeriTile.Triton.FP.TEMlaPair.Forward

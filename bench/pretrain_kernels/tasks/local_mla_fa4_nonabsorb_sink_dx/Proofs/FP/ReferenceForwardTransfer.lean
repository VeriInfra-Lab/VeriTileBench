import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceForwardTransfer
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 24500000
attribute [local irreducible] Transfers

abbrev oldBounds := local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
abbrev newBounds := BufferBounds.bounds
abbrev oldBody := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody
abbrev newBody := Kernels.original.surfaceBody
abbrev slice (body : List ComputeStmt) (i k : Nat) := (body.drop i).take k

private def ports0 : List RegionName := ["input0", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "parameter7", "vadd", "vadd_1", "vadd_2"]
private theorem size0 : ports0.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
  decide +kernel
private def ports1 : List RegionName := ["vadd_3", "vadd_4", "vadd_5", "vadd_6", "vbmm", "vcat", "vcat_1", "vcat_2", "vcat_3", "vcat_4", "vmasked_fill", "vmean"]
private theorem size1 : ports1.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
  decide +kernel
private def ports2 : List RegionName := ["vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmul", "vmul_1", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14"]
private theorem size2 : ports2.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
  decide +kernel
private def ports3 : List RegionName := ["vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_2", "vmul_20", "vmul_3", "vmul_4", "vmul_5", "vmul_6", "vmul_7"]
private theorem size3 : ports3.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
  decide +kernel
private def ports4 : List RegionName := ["vmul_8", "vmul_9", "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1", "vsoftmax", "vsub", "vsub_1", "vto_copy", "vto_copy_1", "vto_copy_14"]
private theorem size4 : ports4.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
  decide +kernel
private def ports5 : List RegionName := ["vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtriu"]
private theorem size5 : ports5.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
  decide +kernel

private def ports : List RegionName := ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5

private theorem capacity (r : RegionName) (member : r ∈ ports) : oldBounds r = newBounds r := by
  have checked : ports.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true := by
    simp only [ports, List.all_append, size0, size1, size2, size3, size4, size5, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem block0 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 0 35) := by
  prove_bound_transfer capacity
private theorem block35 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 35 35) := by
  prove_bound_transfer capacity
private theorem block70 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 70 35) := by
  prove_bound_transfer capacity
private theorem block105 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 105 35) := by
  prove_bound_transfer capacity
private theorem block140 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 140 35) := by
  prove_bound_transfer capacity
private theorem block175 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 175 35) := by
  prove_bound_transfer capacity
private theorem block210 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 210 35) := by
  prove_bound_transfer capacity
private theorem block245 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 245 35) := by
  prove_bound_transfer capacity
private theorem block280 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 280 35) := by
  prove_bound_transfer capacity
private theorem block315 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldBody 315 18) := by
  prove_bound_transfer capacity

private theorem layout : (slice oldBody 0 35 ++ (slice oldBody 35 35 ++ (slice oldBody 70 35 ++ (slice oldBody 105 35 ++ (slice oldBody 140 35 ++ (slice oldBody 175 35 ++ (slice oldBody 210 35 ++ (slice oldBody 245 35 ++ (slice oldBody 280 35 ++ (slice oldBody 315 18)))))))))) = oldBody.take 333 := rfl

theorem execute (M : Algebra Word) (s t : State Word)
    (checked : Trace M oldBounds (oldBody.take 333) s t) :
    Trace M newBounds (newBody.take 333) s t := by
  have compatible : Transfers M oldBounds newBounds (oldBody.take 333) :=
    layout ▸ (append (block0 M) (append (block35 M) (append (block70 M) (append (block105 M) (append (block140 M) (append (block175 M) (append (block210 M) (append (block245 M) (append (block280 M) (block315 M))))))))))
  exact pin ⟨checked.ran, trace M oldBounds newBounds _ compatible s checked.safe⟩ rfl

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceForwardTransfer

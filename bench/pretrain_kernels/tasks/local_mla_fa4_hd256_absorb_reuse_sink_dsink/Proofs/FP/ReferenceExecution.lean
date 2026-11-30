import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem binding : donor = target := rfl

private def ports : List RegionName :=
  ["input0", "input1", "out", "parameter0", "parameter1",
   "parameter2", "parameter3", "parameter4", "parameter5", "parameter6",
   "parameter7", "vadd", "vadd_1", "vadd_2", "vadd_3",
   "vadd_4", "vadd_5", "vadd_6", "vbmm", "vbmm_2",
   "vcat", "vcat_1", "vcat_2", "vcat_3", "vcat_4",
   "vmasked_fill", "vmean", "vmean_1", "vmm", "vmm_1",
   "vmm_2", "vmm_3", "vmm_5", "vmul", "vmul_1",
   "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14",
   "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19",
   "vmul_2", "vmul_20", "vmul_3", "vmul_4", "vmul_5",
   "vmul_6", "vmul_7", "vmul_8", "vmul_9", "vpow_1",
   "vpow_2", "vrsqrt", "vrsqrt_1", "vslice_backward", "vsoftmax",
   "vsoftmax_backward_data", "vsub", "vsub_1", "vsum_1", "vto_copy",
   "vto_copy_1", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20",
   "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_25", "vto_copy_26",
   "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtriu"]

private theorem capacity (r : RegionName) (member : r ∈ ports) : former r = limits r := by
  have matching : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r member)

private theorem limits_0 (M : Algebra Word) :
    Transfers M former limits (slice donor 0 24) := by prove_bound_transfer capacity

private theorem limits_1 (M : Algebra Word) :
    Transfers M former limits (slice donor 24 24) := by prove_bound_transfer capacity

private theorem limits_2 (M : Algebra Word) :
    Transfers M former limits (slice donor 48 24) := by prove_bound_transfer capacity

private theorem limits_3 (M : Algebra Word) :
    Transfers M former limits (slice donor 72 24) := by prove_bound_transfer capacity

private theorem limits_4 (M : Algebra Word) :
    Transfers M former limits (slice donor 96 24) := by prove_bound_transfer capacity

private theorem limits_5 (M : Algebra Word) :
    Transfers M former limits (slice donor 120 24) := by prove_bound_transfer capacity

private theorem limits_6 (M : Algebra Word) :
    Transfers M former limits (slice donor 144 24) := by prove_bound_transfer capacity

private theorem limits_7 (M : Algebra Word) :
    Transfers M former limits (slice donor 168 24) := by prove_bound_transfer capacity

private theorem limits_8 (M : Algebra Word) :
    Transfers M former limits (slice donor 192 24) := by prove_bound_transfer capacity

private theorem limits_9 (M : Algebra Word) :
    Transfers M former limits (slice donor 216 24) := by prove_bound_transfer capacity

private theorem limits_10 (M : Algebra Word) :
    Transfers M former limits (slice donor 240 24) := by prove_bound_transfer capacity

private theorem limits_11 (M : Algebra Word) :
    Transfers M former limits (slice donor 264 24) := by prove_bound_transfer capacity

private theorem limits_12 (M : Algebra Word) :
    Transfers M former limits (slice donor 288 24) := by prove_bound_transfer capacity

private theorem limits_13 (M : Algebra Word) :
    Transfers M former limits (slice donor 312 24) := by prove_bound_transfer capacity

private theorem limits_14 (M : Algebra Word) :
    Transfers M former limits (slice donor 336 24) := by prove_bound_transfer capacity

private theorem limits_15 (M : Algebra Word) :
    Transfers M former limits (slice donor 360 15) := by prove_bound_transfer capacity

private theorem layout :
    slice donor 0 24 ++ (slice donor 24 24 ++ (slice donor 48 24 ++ (slice donor 72 24 ++ (slice donor 96 24 ++ (slice donor 120 24 ++ (slice donor 144 24 ++ (slice donor 168 24 ++ (slice donor 192 24 ++ (slice donor 216 24 ++ (slice donor 240 24 ++ (slice donor 264 24 ++ (slice donor 288 24 ++ (slice donor 312 24 ++ (slice donor 336 24 ++ (slice donor 360 15))))))))))))))) = donor := rfl

private theorem transport_limits (M : Algebra Word) : Transfers M former limits donor :=
  layout ▸ append (limits_0 M) (append (limits_1 M) (append (limits_2 M) (append (limits_3 M) (append (limits_4 M) (append (limits_5 M) (append (limits_6 M) (append (limits_7 M) (append (limits_8 M) (append (limits_9 M) (append (limits_10 M) (append (limits_11 M) (append (limits_12 M) (append (limits_13 M) (append (limits_14 M) ((limits_15 M))))))))))))))))

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (inputs : local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.arithmetic rest) limits target s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, word⟩ := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.execute rest s inputs sink
  have verified : Trace (local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.arithmetic rest) limits donor s t :=
    ⟨ran.ran, trace _ former limits _ (transport_limits _) s ran.safe⟩
  exact ⟨t, pin verified binding, word⟩

#axiomsClean binding
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.ReferenceExecution

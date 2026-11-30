import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateAttentionInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody.take 266
private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (donor.drop offset).take count
private abbrev arithmetic := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.arithmetic
abbrev Ready := local_mla_fa4_hd256_absorb_sink_dsink.CandidateAttentionInput.Ready

private theorem binding : donor.take 266 = target := rfl

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4",
   "candidate_vadd_5", "candidate_vcat", "candidate_vcat_1", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul", "candidate_vmul_1",
   "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14",
   "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19",
   "candidate_vmul_2", "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6",
   "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2",
   "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsub", "candidate_vsub_1", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20",
   "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5",
   "candidate_vto_copy_6", "input0", "parameter0", "parameter1", "parameter2",
   "parameter3", "parameter4", "parameter5", "parameter6", "parameter7"]

private theorem capacity (r : RegionName) (member : r ∈ ports) : former r = limits r := by
  have matching : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r member)

private theorem limits_0 (M : Algebra Word) :
    Transfers M former limits (slice 0 24) := by prove_bound_transfer capacity

private theorem limits_1 (M : Algebra Word) :
    Transfers M former limits (slice 24 24) := by prove_bound_transfer capacity

private theorem limits_2 (M : Algebra Word) :
    Transfers M former limits (slice 48 24) := by prove_bound_transfer capacity

private theorem limits_3 (M : Algebra Word) :
    Transfers M former limits (slice 72 24) := by prove_bound_transfer capacity

private theorem limits_4 (M : Algebra Word) :
    Transfers M former limits (slice 96 24) := by prove_bound_transfer capacity

private theorem limits_5 (M : Algebra Word) :
    Transfers M former limits (slice 120 24) := by prove_bound_transfer capacity

private theorem limits_6 (M : Algebra Word) :
    Transfers M former limits (slice 144 24) := by prove_bound_transfer capacity

private theorem limits_7 (M : Algebra Word) :
    Transfers M former limits (slice 168 24) := by prove_bound_transfer capacity

private theorem limits_8 (M : Algebra Word) :
    Transfers M former limits (slice 192 24) := by prove_bound_transfer capacity

private theorem limits_9 (M : Algebra Word) :
    Transfers M former limits (slice 216 24) := by prove_bound_transfer capacity

private theorem limits_10 (M : Algebra Word) :
    Transfers M former limits (slice 240 24) := by prove_bound_transfer capacity

private theorem limits_11 (M : Algebra Word) :
    Transfers M former limits (slice 264 2) := by prove_bound_transfer capacity

private theorem layout :
    (((slice 0 24 ++ (slice 24 24 ++ slice 48 24)) ++ (slice 72 24 ++ (slice 96 24 ++ slice 120 24))) ++ ((slice 144 24 ++ (slice 168 24 ++ slice 192 24)) ++ (slice 216 24 ++ (slice 240 24 ++ slice 264 2)))) = donor.take 266 := rfl

private theorem transport_limits (M : Algebra Word) : Transfers M former limits (donor.take 266) :=
  layout ▸ (append (append (append (limits_0 M) (append (limits_1 M) (limits_2 M))) (append (limits_3 M) (append (limits_4 M) (limits_5 M)))) (append (append (limits_6 M) (append (limits_7 M) (limits_8 M))) (append (limits_9 M) (append (limits_10 M) (limits_11 M)))))

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (arithmetic rest) limits target s t ∧ Ready t := by
  obtain ⟨t, ran, ready⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateAttentionInput.execute rest s input sink gradient
  have verified : Trace (arithmetic rest) limits (donor.take 266) s t :=
    ⟨ran.ran, trace _ former limits _ (transport_limits _) s ran.safe⟩
  exact ⟨t, pin verified binding, ready⟩

#axiomsClean binding
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateAttentionInput

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource.Prefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private def prefixPorts : List RegionName :=
  ["0", "1024", "1048576", "128",
   "129", "131072", "1536", "192",
   "2", "2048", "256", "294912",
   "32", "32768", "393216", "4096",
   "48", "512", "513", "524288",
   "576", "64", "65536", "8",
   "8192", "candidate_vadd", "candidate_vadd_1", "candidate_vadd_2",
   "candidate_vadd_3", "candidate_vadd_4", "candidate_vadd_5", "candidate_vcat",
   "candidate_vcat_1", "candidate_vcat_4", "candidate_vcat_5", "candidate_vcos",
   "candidate_vdiv", "candidate_vindex", "candidate_vindex_1", "candidate_vmean",
   "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2",
   "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11",
   "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15",
   "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19",
   "candidate_vmul_2", "candidate_vmul_20", "candidate_vmul_3", "candidate_vmul_4",
   "candidate_vmul_5", "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8",
   "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2", "candidate_vpow_3",
   "candidate_vreciprocal", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsin",
   "candidate_vsub_4", "candidate_vsub_5", "candidate_vto_copy", "candidate_vto_copy_1",
   "candidate_vto_copy_14", "candidate_vto_copy_15", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_3",
   "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "input0",
   "parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6"]

private theorem prefixCapacity (r : RegionName) (member : r ∈ prefixPorts) :
    former r = limits r := by
  have checked : prefixPorts.all (fun r => decide (former r = limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem bounds0 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 0 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 17 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 34 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 51 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 68 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds5 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 85 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds6 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 102 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds7 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 119 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds8 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 136 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds9 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 153 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds10 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 170 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds11 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 187 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds12 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 204 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds13 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 221 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds14 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 238 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds15 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 255 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds16 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 272 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds17 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 289 17) := by
  prove_bound_transfer prefixCapacity

private theorem bounds18 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 306 14) := by
  prove_bound_transfer prefixCapacity

private theorem donorBody_layout :
    slice donorBody 0 17 ++ (slice donorBody 17 17 ++ (slice donorBody 34 17 ++ (slice donorBody 51 17 ++ (slice donorBody 68 17 ++ (slice donorBody 85 17 ++ (slice donorBody 102 17 ++ (slice donorBody 119 17 ++ (slice donorBody 136 17 ++ (slice donorBody 153 17 ++ (slice donorBody 170 17 ++ (slice donorBody 187 17 ++ (slice donorBody 204 17 ++ (slice donorBody 221 17 ++ (slice donorBody 238 17 ++ (slice donorBody 255 17 ++ (slice donorBody 272 17 ++ (slice donorBody 289 17 ++ (slice donorBody 306 14)))))))))))))))))) = slice donorBody 0 320 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donorBody 0 320) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (append (bounds17 M) (bounds18 M)))))))))))))))))))

private theorem same_source : targetBody.take 320 = donorBody.take 320 := rfl

attribute [local irreducible] Kernels.candidate in
theorem transport (M : Algebra Word) {s t : State Word}
    (old : Trace M former (donorBody.take 320) s t) :
    Trace M limits (targetBody.take 320) s t := by
  rw [same_source]
  exact ⟨old.ran, trace M former limits _ (bounded M) s old.safe⟩

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource.Prefix

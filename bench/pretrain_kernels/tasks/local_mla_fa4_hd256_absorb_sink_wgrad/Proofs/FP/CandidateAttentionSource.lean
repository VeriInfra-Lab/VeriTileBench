import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev limits := WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

def names : Renaming :=
  ⟨Equiv.refl _, (Equiv.swap ("candidate_vto_copy_18" : RegionName) "candidate_vto_copy_14").trans
    (Equiv.swap "candidate_vto_copy_5" "candidate_vto_copy_18")⟩

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_2", "candidate_vadd_3",
   "candidate_vadd_4", "candidate_vadd_5", "candidate_vbmm_4", "candidate_vbmm_5",
   "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vbmm_9",
   "candidate_vcat", "candidate_vcat_1", "candidate_vcat_10", "candidate_vcat_5",
   "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9",
   "candidate_vgt_2", "candidate_vgt_3", "candidate_vlogsumexp_2", "candidate_vlogsumexp_3",
   "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmm_8",
   "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13",
   "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17",
   "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_22", "candidate_vmul_23",
   "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2",
   "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsoftmax_2", "candidate_vsoftmax_3",
   "candidate_vsub", "candidate_vsub_1", "candidate_vsub_4", "candidate_vsub_5",
   "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22",
   "candidate_vto_copy_3", "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vto_copy_37",
   "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_4", "candidate_vto_copy_40",
   "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_5", "candidate_vto_copy_6",
   "input0", "input1"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel Kernels.candidate in
private theorem transport {start count : Nat} (M : Algebra Word) (s t : State Word)
    (binding : ProgramCorrespondence names (slice donor start count) (slice target start count))
    (caps : Transfers M former (sourceBounds names limits) (slice donor start count))
    (old : Trace M former (slice donor start count) (relabel names.symm s) t) :
    Trace M limits (slice target start count) s (relabel names t) :=
  binding.transfer_trace M limits s t old.ran (trace M former (sourceBounds names limits) _ caps _ old.safe)

private theorem binding90 :
    ProgramCorrespondence names (slice donor 90 20) (slice target 90 20) := by
  prove_reduction_correspondence

private theorem bounded90 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 90 20) := by
  prove_bound_transfer capacity

private theorem binding110 :
    ProgramCorrespondence names (slice donor 110 20) (slice target 110 20) := by
  prove_reduction_correspondence

private theorem bounded110 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 110 20) := by
  prove_bound_transfer capacity

private theorem binding130 :
    ProgramCorrespondence names (slice donor 130 17) (slice target 130 17) := by
  prove_reduction_correspondence

private theorem bounded130 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 130 17) := by
  prove_bound_transfer capacity

private theorem query_donor : (slice donor 90 20 ++ (slice donor 110 20 ++ slice donor 130 17)) = slice donor 90 57 := rfl

private theorem query_target : (slice target 90 20 ++ (slice target 110 20 ++ slice target 130 17)) = slice target 90 57 := rfl

theorem query (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 90 57) (relabel names.symm s) t) :
    Trace M limits (slice target 90 57) s (relabel names t) :=
  transport M s t (query_donor ▸ query_target ▸ (join binding90 (join binding110 binding130)))
    (query_donor ▸ (append (bounded90 M) (append (bounded110 M) (bounded130 M)))) old

private theorem binding147 :
    ProgramCorrespondence names (slice donor 147 20) (slice target 147 20) := by
  prove_reduction_correspondence

private theorem bounded147 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 147 20) := by
  prove_bound_transfer capacity

private theorem binding167 :
    ProgramCorrespondence names (slice donor 167 20) (slice target 167 20) := by
  prove_reduction_correspondence

private theorem bounded167 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 167 20) := by
  prove_bound_transfer capacity

private theorem binding187 :
    ProgramCorrespondence names (slice donor 187 9) (slice target 187 9) := by
  prove_reduction_correspondence

private theorem bounded187 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 187 9) := by
  prove_bound_transfer capacity

private theorem key_donor : (slice donor 147 20 ++ (slice donor 167 20 ++ slice donor 187 9)) = slice donor 147 49 := rfl

private theorem key_target : (slice target 147 20 ++ (slice target 167 20 ++ slice target 187 9)) = slice target 147 49 := rfl

theorem key (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 147 49) (relabel names.symm s) t) :
    Trace M limits (slice target 147 49) s (relabel names t) :=
  transport M s t (key_donor ▸ key_target ▸ (join binding147 (join binding167 binding187)))
    (key_donor ▸ (append (bounded147 M) (append (bounded167 M) (bounded187 M)))) old

private theorem binding196 :
    ProgramCorrespondence names (slice donor 196 16) (slice target 196 16) := by
  prove_reduction_correspondence

private theorem bounded196 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 196 16) := by
  prove_bound_transfer capacity

private theorem binding212 :
    ProgramCorrespondence names (slice donor 212 19) (slice target 212 19) := by
  prove_reduction_correspondence

private theorem bounded212 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 212 19) := by
  prove_bound_transfer capacity

private theorem queryRotation_donor : (slice donor 196 16 ++ slice donor 212 19) = slice donor 196 35 := rfl

private theorem queryRotation_target : (slice target 196 16 ++ slice target 212 19) = slice target 196 35 := rfl

theorem queryRotation (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 196 35) (relabel names.symm s) t) :
    Trace M limits (slice target 196 35) s (relabel names t) :=
  transport M s t (queryRotation_donor ▸ queryRotation_target ▸ (join binding196 binding212))
    (queryRotation_donor ▸ (append (bounded196 M) (bounded212 M))) old

private theorem binding231 :
    ProgramCorrespondence names (slice donor 231 16) (slice target 231 16) := by
  prove_reduction_correspondence

private theorem bounded231 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 231 16) := by
  prove_bound_transfer capacity

private theorem binding247 :
    ProgramCorrespondence names (slice donor 247 19) (slice target 247 19) := by
  prove_reduction_correspondence

private theorem bounded247 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 247 19) := by
  prove_bound_transfer capacity

private theorem keyRotation_donor : (slice donor 231 16 ++ slice donor 247 19) = slice donor 231 35 := rfl

private theorem keyRotation_target : (slice target 231 16 ++ slice target 247 19) = slice target 231 35 := rfl

theorem keyRotation (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 231 35) (relabel names.symm s) t) :
    Trace M limits (slice target 231 35) s (relabel names t) :=
  transport M s t (keyRotation_donor ▸ keyRotation_target ▸ (join binding231 binding247))
    (keyRotation_donor ▸ (append (bounded231 M) (bounded247 M))) old

private theorem binding266 :
    ProgramCorrespondence names (slice donor 266 8) (slice target 266 8) := by
  prove_reduction_correspondence

private theorem bounded266 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 266 8) := by
  prove_bound_transfer capacity

theorem upstream (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 266 8) (relabel names.symm s) t) :
    Trace M limits (slice target 266 8) s (relabel names t) :=
  transport M s t binding266 (bounded266 M) old

private theorem binding274 :
    ProgramCorrespondence names (slice donor 274 4) (slice target 274 4) := by
  prove_reduction_correspondence

private theorem bounded274 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 274 4) := by
  prove_bound_transfer capacity

theorem absorbedKey (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 274 4) (relabel names.symm s) t) :
    Trace M limits (slice target 274 4) s (relabel names t) :=
  transport M s t binding274 (bounded274 M) old

private theorem binding278 :
    ProgramCorrespondence names (slice donor 278 4) (slice target 278 4) := by
  prove_reduction_correspondence

private theorem bounded278 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 278 4) := by
  prove_bound_transfer capacity

theorem values (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 278 4) (relabel names.symm s) t) :
    Trace M limits (slice target 278 4) s (relabel names t) :=
  transport M s t binding278 (bounded278 M) old

private theorem binding282 :
    ProgramCorrespondence names (slice donor 282 10) (slice target 282 10) := by
  prove_reduction_correspondence

private theorem bounded282 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 282 10) := by
  prove_bound_transfer capacity

private theorem binding292 :
    ProgramCorrespondence names (slice donor 292 10) (slice target 292 10) := by
  prove_reduction_correspondence

private theorem bounded292 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 292 10) := by
  prove_bound_transfer capacity

private theorem packedHeads_donor : (slice donor 282 10 ++ slice donor 292 10) = slice donor 282 20 := rfl

private theorem packedHeads_target : (slice target 282 10 ++ slice target 292 10) = slice target 282 20 := rfl

theorem packedHeads (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 282 20) (relabel names.symm s) t) :
    Trace M limits (slice target 282 20) s (relabel names t) :=
  transport M s t (packedHeads_donor ▸ packedHeads_target ▸ (join binding282 binding292))
    (packedHeads_donor ▸ (append (bounded282 M) (bounded292 M))) old

private theorem binding302 :
    ProgramCorrespondence names (slice donor 302 13) (slice target 302 13) := by
  prove_reduction_correspondence

private theorem bounded302 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 302 13) := by
  prove_bound_transfer capacity

private theorem binding315 :
    ProgramCorrespondence names (slice donor 315 13) (slice target 315 13) := by
  prove_reduction_correspondence

private theorem bounded315 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 315 13) := by
  prove_bound_transfer capacity

private theorem firstScores_donor : (slice donor 302 13 ++ slice donor 315 13) = slice donor 302 26 := rfl

private theorem firstScores_target : (slice target 302 13 ++ slice target 315 13) = slice target 302 26 := rfl

theorem firstScores (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 302 26) (relabel names.symm s) t) :
    Trace M limits (slice target 302 26) s (relabel names t) :=
  transport M s t (firstScores_donor ▸ firstScores_target ▸ (join binding302 binding315))
    (firstScores_donor ▸ (append (bounded302 M) (bounded315 M))) old

private theorem binding328 :
    ProgramCorrespondence names (slice donor 328 12) (slice target 328 12) := by
  prove_reduction_correspondence

private theorem bounded328 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 328 12) := by
  prove_bound_transfer capacity

private theorem binding340 :
    ProgramCorrespondence names (slice donor 340 21) (slice target 340 21) := by
  prove_reduction_correspondence

private theorem bounded340 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 340 21) := by
  prove_bound_transfer capacity

private theorem binding361 :
    ProgramCorrespondence names (slice donor 361 19) (slice target 361 19) := by
  prove_reduction_correspondence

private theorem bounded361 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 361 19) := by
  prove_bound_transfer capacity

private theorem firstAttention_donor : (slice donor 328 12 ++ (slice donor 340 21 ++ slice donor 361 19)) = slice donor 328 52 := rfl

private theorem firstAttention_target : (slice target 328 12 ++ (slice target 340 21 ++ slice target 361 19)) = slice target 328 52 := rfl

theorem firstAttention (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 328 52) (relabel names.symm s) t) :
    Trace M limits (slice target 328 52) s (relabel names t) :=
  transport M s t (firstAttention_donor ▸ firstAttention_target ▸ (join binding328 (join binding340 binding361)))
    (firstAttention_donor ▸ (append (bounded328 M) (append (bounded340 M) (bounded361 M)))) old

private theorem binding380 :
    ProgramCorrespondence names (slice donor 380 16) (slice target 380 16) := by
  prove_reduction_correspondence

private theorem bounded380 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 380 16) := by
  prove_bound_transfer capacity

private theorem binding396 :
    ProgramCorrespondence names (slice donor 396 20) (slice target 396 20) := by
  prove_reduction_correspondence

private theorem bounded396 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 396 20) := by
  prove_bound_transfer capacity

private theorem binding416 :
    ProgramCorrespondence names (slice donor 416 22) (slice target 416 22) := by
  prove_reduction_correspondence

private theorem bounded416 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 416 22) := by
  prove_bound_transfer capacity

private theorem secondAttention_donor : (slice donor 380 16 ++ (slice donor 396 20 ++ slice donor 416 22)) = slice donor 380 58 := rfl

private theorem secondAttention_target : (slice target 380 16 ++ (slice target 396 20 ++ slice target 416 22)) = slice target 380 58 := rfl

theorem secondAttention (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 380 58) (relabel names.symm s) t) :
    Trace M limits (slice target 380 58) s (relabel names t) :=
  transport M s t (secondAttention_donor ▸ secondAttention_target ▸ (join binding380 (join binding396 binding416)))
    (secondAttention_donor ▸ (append (bounded380 M) (append (bounded396 M) (bounded416 M)))) old

private theorem binding438 :
    ProgramCorrespondence names (slice donor 438 9) (slice target 438 9) := by
  prove_reduction_correspondence

private theorem bounded438 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 438 9) := by
  prove_bound_transfer capacity

private theorem binding447 :
    ProgramCorrespondence names (slice donor 447 9) (slice target 447 9) := by
  prove_reduction_correspondence

private theorem bounded447 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 447 9) := by
  prove_bound_transfer capacity

private theorem joined_donor : (slice donor 438 9 ++ slice donor 447 9) = slice donor 438 18 := rfl

private theorem joined_target : (slice target 438 9 ++ slice target 447 9) = slice target 438 18 := rfl

theorem joined (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 438 18) (relabel names.symm s) t) :
    Trace M limits (slice target 438 18) s (relabel names t) :=
  transport M s t (joined_donor ▸ joined_target ▸ (join binding438 binding447))
    (joined_donor ▸ (append (bounded438 M) (bounded447 M))) old

private theorem attention_donor :
    (slice donor 282 10 ++ (slice donor 292 10 ++ (slice donor 302 13 ++ (slice donor 315 13 ++ (slice donor 328 12 ++ (slice donor 340 21 ++ (slice donor 361 19 ++ (slice donor 380 16 ++ (slice donor 396 20 ++ (slice donor 416 22 ++ (slice donor 438 9 ++ slice donor 447 9))))))))))) = slice donor 282 174 := rfl

private theorem attention_target :
    (slice target 282 10 ++ (slice target 292 10 ++ (slice target 302 13 ++ (slice target 315 13 ++ (slice target 328 12 ++ (slice target 340 21 ++ (slice target 361 19 ++ (slice target 380 16 ++ (slice target 396 20 ++ (slice target 416 22 ++ (slice target 438 9 ++ slice target 447 9))))))))))) = slice target 282 174 := rfl

theorem attention (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 282 174) (relabel names.symm s) t) :
    Trace M limits (slice target 282 174) s (relabel names t) :=
  transport M s t (attention_donor ▸ attention_target ▸ (join binding282 (join binding292 (join binding302 (join binding315 (join binding328 (join binding340 (join binding361 (join binding380 (join binding396 (join binding416 (join binding438 binding447))))))))))))
    (attention_donor ▸ (append (bounded282 M) (append (bounded292 M) (append (bounded302 M) (append (bounded315 M) (append (bounded328 M) (append (bounded340 M) (append (bounded361 M) (append (bounded380 M) (append (bounded396 M) (append (bounded416 M) (append (bounded438 M) (bounded447 M))))))))))))) old

#axiomsClean attention

#axiomsClean query
#axiomsClean key
#axiomsClean queryRotation
#axiomsClean keyRotation
#axiomsClean upstream
#axiomsClean absorbedKey
#axiomsClean values
#axiomsClean packedHeads
#axiomsClean firstScores
#axiomsClean firstAttention
#axiomsClean secondAttention
#axiomsClean joined
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource

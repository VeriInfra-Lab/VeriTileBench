import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.Projections
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.FirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.FirstFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.SecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.SecondFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private abbrev DonorReady := local_mla_fa4_hd256_absorb_wgrad.CandidateRotary.Ready

private theorem input (s : State Word) (rotation : CandidateRotary.Ready s) :
    DonorReady (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "candidate_vmm_1") (by decide +kernel) rotation.query,
    source_memory (names := names) (source := "candidate_vto_copy_20") (by decide +kernel) rotation.coefficients,
    source_memory (names := names) (source := "candidate_vcat") (by decide +kernel) rotation.queryRotary,
    source_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel) rotation.keyRotary,
    source_memory (names := names) (source := "candidate_vto_copy_16") (by decide +kernel) rotation.keyHeads,
    source_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel) rotation.outputWeight,
    source_memory (names := names) (source := "input1") (by decide +kernel) rotation.gradient⟩

private theorem layout (code : List ComputeStmt) :
    slice code 256 16 ++ (slice code 272 46 ++ (slice code 318 31 ++ (slice code 349 36 ++
      (slice code 385 31 ++ slice code 416 10)))) = slice code 256 170 := by
  unfold slice
  rw [← List.drop_drop (i := 31) (j := 385), ← List.take_add]
  rw [← List.drop_drop (i := 36) (j := 349), ← List.take_add]
  rw [← List.drop_drop (i := 31) (j := 318), ← List.take_add]
  rw [← List.drop_drop (i := 46) (j := 272), ← List.take_add]
  rw [← List.drop_drop (i := 16) (j := 256), ← List.take_add]

private theorem source : ProgramCorrespondence names (slice donorBody 256 170) (slice targetBody 256 170) :=
  layout donorBody ▸ layout targetBody ▸
    join Projections.correspondence (join FirstScores.correspondence (join FirstFinish.correspondence
      (join SecondScores.correspondence (join SecondFinish.correspondence Join.correspondence))))

private theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donorBody 256 170) :=
  layout donorBody ▸ append (Projections.bounded M) (append (FirstScores.bounded M) (append (FirstFinish.bounded M)
    (append (SecondScores.bounded M) (append (SecondFinish.bounded M) (Join.bounded M)))))

private theorem frame {code : List ComputeStmt} {ports : List RegionName}
    (checked : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (present : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp checked r present

private theorem projection_frames :
    (["candidate_vmm_1", "candidate_vto_copy_20", "candidate_vcat", "candidate_vcat_1",
      "candidate_vto_copy_16", "candidate_vto_copy_6", "input1"] : List RegionName).all
        (fun r => (slice donorBody 256 16).all (avoids r)) = Bool.true := by decide +kernel

private theorem attention_frames :
    (["candidate_vbmm_5", "candidate_vmm_8"] : List RegionName).all
      (fun r => (slice donorBody 272 154).all (avoids r)) = Bool.true := by decide +kernel

open local_mla_fa4_hd256_absorb_wgrad.CandidateProjections (keep)

private theorem keep_rotation {M : Algebra Word} {s t : State Word}
    (ran : Trace M former (slice donorBody 256 16) s t) (rotation : DonorReady s) : DonorReady t := by
  exact ⟨keep ran (frame projection_frames (by decide)) rotation.query,
    keep ran (frame projection_frames (by decide)) rotation.coefficients,
    keep ran (frame projection_frames (by decide)) rotation.queryRotary,
    keep ran (frame projection_frames (by decide)) rotation.keyRotary,
    keep ran (frame projection_frames (by decide)) rotation.keyHeads,
    keep ran (frame projection_frames (by decide)) rotation.outputWeight,
    keep ran (frame projection_frames (by decide)) rotation.gradient⟩

private theorem donor_layout : slice donorBody 256 16 ++ slice donorBody 272 154 = slice donorBody 256 170 := rfl

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
  key : MemoryAs s "candidate_vcat_4" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  values : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)
  gradient : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)
  joined : MemoryAs s "candidate_vcat_5" 524288 (fun _ => bf plus16)
  normalizers : MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (rotation : CandidateRotary.Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 256 170) s t ∧ Ready t := by
  let seed := relabel names.symm s
  let prepared := input s rotation
  obtain ⟨a, project, grad, keys, values⟩ :=
    local_mla_fa4_hd256_absorb_wgrad.CandidateProjections.execute (withLog rest) seed prepared
  have saved := keep_rotation project prepared
  have valueAt : MemoryAs a "candidate_vbmm_5" 524288 (fun _ => bf plus16) := fun i live => values i live
  obtain ⟨t, attention, result⟩ := local_mla_fa4_hd256_absorb_wgrad.CandidateAttention.execute rest a saved keys valueAt
  have ran : Trace (backend rest) former (slice donorBody 256 170) seed t :=
    pin (project.concat attention) donor_layout
  exact ⟨relabel names t, transfer (backend rest) _ _ s t source (bounded (backend rest)) ran,
    ⟨target_memory (names := names) (source := "candidate_vcat_3") (by decide +kernel) result.query,
      target_memory (names := names) (source := "candidate_vcat_4") (by decide +kernel) result.key,
      target_memory (names := names) (source := "candidate_vbmm_5") (by decide +kernel)
        (keep attention (frame attention_frames (by decide)) valueAt),
      target_memory (names := names) (source := "candidate_vmm_8") (by decide +kernel)
        (keep attention (frame attention_frames (by decide)) grad),
      target_memory (names := names) (source := "candidate_vcat_5") (by decide +kernel) result.values,
      target_memory (names := names) (source := "candidate_vcat_6") (by decide +kernel) result.normalizers⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateForward

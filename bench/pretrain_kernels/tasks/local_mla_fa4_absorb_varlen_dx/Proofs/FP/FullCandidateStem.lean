import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateNormalizationReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateTrigSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullAngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullCandidateStem

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane initialLatent sixteen32 inverse16 one16 sixteen16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared Inputs)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (primitive backend withSincos)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_absorb_varlen_fwd
open local_mla_fa4_absorb_varlen_fwd.CandidateSource (slice donorBody targetBody former limits names join transfer)
open FiniteAngleCast (FiniteMemory)
open FullCandidateRotation (finite_keep)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17500000

structure Saved (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_18" 32768 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 128 (fun _ => fp inverse16)
  keyInput : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)
  keyNorm : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))

def savedRegions : List RegionName :=
  ["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20", "candidate_vrsqrt_1",
    "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy", "candidate_vto_copy_2", "candidate_vto_copy_3"]

theorem keep_saved {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {program : List ComputeStmt}
    (ran : Trace M b program s t) (data : Saved s)
    (frame : savedRegions.all (fun r => program.all (avoids r)) = Bool.true) : Saved t := by
  have cell {r : RegionName} {n : Nat} {v : Nat → Cell Word} (member : r ∈ savedRegions)
      (before : MemoryAs s r n v) : MemoryAs t r n v :=
    keep ran (List.all_eq_true.mp frame r member) before
  exact ⟨cell (by decide) data.queryInput, cell (by decide) data.queryNorm,
    cell (by decide) data.keyInput, cell (by decide) data.keyNorm, cell (by decide) data.queryGain,
    cell (by decide) data.keyGain, cell (by decide) data.queryWeight, cell (by decide) data.queryHeads,
    cell (by decide) data.keyWeight⟩

structure Projected (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  cosine : FiniteMemory s "candidate_vto_copy_14" 8192
  sine : FiniteMemory s "candidate_vto_copy_15" 8192
  saved : Saved s

private theorem input_at_source {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.wq,
    source_memory (names := names) (by decide +kernel) input.gq,
    source_memory (names := names) (by decide +kernel) input.projQ,
    source_memory (names := names) (by decide +kernel) input.wk,
    source_memory (names := names) (by decide +kernel) input.gk,
    source_memory (names := names) (by decide +kernel) input.projK,
    source_memory (names := names) (by decide +kernel) input.wo,
    source_memory (names := names) (by decide +kernel) input.tokens⟩

private theorem keep_packed {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (run : Trace M limits code s t) (packed : Prepared "candidate_" (relabel names.symm s))
    (check : (["input0", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2",
       "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6"] : List RegionName).all
        (fun r => code.all (avoids r)) = Bool.true) : Prepared "candidate_" (relabel names.symm t) := by
  have cell {r : RegionName} {n : Nat} {words : Nat → Cell Word}
      (seen : names.regions r ∈ (["input0", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2",
       "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6"] : List RegionName))
      (before : MemoryAs (relabel names.symm s) r n words) : MemoryAs (relabel names.symm t) r n words :=
    source_memory (names := names) rfl
      (keep run (List.all_eq_true.mp check _ seen)
        (relabel_inverse names s ▸ target_memory (names := names) rfl before))
  exact ⟨cell (by decide +kernel) packed.tokens, cell (by decide +kernel) packed.queryWeight,
    cell (by decide +kernel) packed.queryGain, cell (by decide +kernel) packed.queryHeads,
    cell (by decide +kernel) packed.keyWeight, cell (by decide +kernel) packed.keyGain,
    cell (by decide +kernel) packed.keyHeads, cell (by decide +kernel) packed.outputWeight⟩

attribute [local irreducible] relabel in
private theorem trig_candidate (rest : Algebra Word) (s : State Word)
    (angles : MemoryAs s "candidate_vmul_8" 4096 (fun i => fp (FiniteAngles.word i))) :
    ∃ t, Trace (backend rest) CandidateTrigSource.limits (slice targetBody 109 35) s t ∧
      FiniteMemory t "candidate_vto_copy_14" 8192 ∧ FiniteMemory t "candidate_vto_copy_15" 8192 := by
  let rename := CandidateTrigSource.names
  obtain ⟨t, ran, cos, sin⟩ := FullTrigonometry.execute rest (relabel rename.symm s)
    (source_memory (names := rename) rfl angles)
  refine ⟨relabel rename t, CandidateTrigSource.Execute.transport (backend rest) s t ran, ?_, ?_⟩
  · intro i live
    obtain ⟨v, word, h⟩ := cos i live
    exact ⟨v, (relabel_mem rename t "vto_copy_14" i).trans word, h⟩
  · intro i live
    obtain ⟨v, word, h⟩ := sin i live
    exact ⟨v, (relabel_mem rename t "vto_copy_15" i).trans word, h⟩

#axiomsClean trig_candidate

private abbrev positionNames := CandidateTrigSource.names

private theorem position_source :
    ProgramCorrespondence positionNames (ReferencePosition.Index.code 128).surfaceBody (slice targetBody 80 4) := by
  prove_gradient_correspondence

private theorem donor_layout :
    slice donorBody 80 57 ++ slice donorBody 137 49 = slice donorBody 80 106 := rfl

private theorem target_layout :
    slice targetBody 144 57 ++ slice targetBody 201 49 = slice targetBody 144 106 := rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 250) s t ∧ Projected t := by
  let M := backend rest
  obtain ⟨u, donorP, packed⟩ := ProjectionRun.candidate Bool.false (withSincos rest)
    (relabel names.symm s) (input_at_source input)
  let a := relabel names u
  have projection := CandidateSource.Projection.transport M s u donorP
  let pos := ReferencePosition.Index.evaluate M 128 (relabel positionNames.symm a)
  let b := relabel positionNames pos.val
  have position := position_source.transfer_trace M limits a pos.val pos.property
    (ReferencePosition.Index.safe M 128 _ (sourceBounds positionNames limits) (by decide +kernel))
  obtain ⟨c, angles, angleWords⟩ := FullAngleFrequency.candidate rest b
  obtain ⟨d, trig, cos, sin⟩ := trig_candidate rest c angleWords
  have beforeProject := position.concat (angles.concat trig)
  have again : Prepared "candidate_" (relabel names.symm a) := (relabel_inverse names.symm u).symm ▸ packed
  have kept := keep_packed beforeProject again (by decide +kernel)
  obtain ⟨v, donor, values⟩ := ProjectedRun.candidate (primitive rest) Bool.false (relabel names.symm d)
    divisor kept
  have readback := CandidateNormalizationReadback.execute (primitive rest) (relabel names.symm d) v
    divisor kept donor values.latent
  have saved : Saved (relabel names v) := ⟨
    target_memory (names := names) rfl readback.queryInput, target_memory (names := names) rfl readback.queryNorm,
    target_memory (names := names) rfl readback.keyInput, target_memory (names := names) rfl readback.keyNorm,
    target_memory (names := names) rfl (keep donor (by decide +kernel) kept.queryGain),
    target_memory (names := names) rfl (keep donor (by decide +kernel) kept.keyGain),
    target_memory (names := names) rfl (keep donor (by decide +kernel) kept.queryWeight),
    target_memory (names := names) rfl (keep donor (by decide +kernel) kept.queryHeads),
    target_memory (names := names) rfl (keep donor (by decide +kernel) kept.keyWeight)⟩
  have binding : ProgramCorrespondence names (slice donorBody 80 106) (slice targetBody 144 106) := by
    rw [← donor_layout, ← target_layout]
    exact join CandidateSource.Query.correspondence CandidateSource.Key.correspondence
  have capacity : Transfers M former (sourceBounds names limits) (slice donorBody 80 106) := by
    rw [← donor_layout]
    exact append (CandidateSource.Query.bounded M) (CandidateSource.Key.bounded M)
  have projected := transfer M _ _ d v binding capacity donor
  have at84 := concatenate_prefix (body := targetBody) (offset := 80) (count := 4) projection position
  have at109 := concatenate_prefix (body := targetBody) (offset := 84) (count := 25) at84 angles
  have at144 := concatenate_prefix (body := targetBody) (offset := 109) (count := 35) at109 trig
  exact ⟨relabel names v, concatenate_prefix (body := targetBody) (offset := 144) (count := 106) at144 projected,
    ⟨target_memory (names := names) rfl values.query, target_memory (names := names) rfl values.latent,
      target_memory (names := names) rfl values.normalized, target_memory (names := names) rfl values.keyHeads,
      target_memory (names := names) rfl values.outputWeight,
      finite_keep projected (by decide +kernel) cos, finite_keep projected (by decide +kernel) sin, saved⟩⟩

#axiomsClean keep_saved
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullCandidateStem

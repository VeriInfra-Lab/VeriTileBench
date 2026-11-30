import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateStem

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared Inputs)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (primitive backend withSincos)
open TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateSource (slice donorBody targetBody former limits names join transfer)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17500000

abbrev Cosine := ReferenceTrigonometry.narrow ReferenceTrigonometry.cosine
abbrev Sine := ReferenceTrigonometry.narrow ReferenceTrigonometry.sine

structure Projected (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  cosine : MemoryAs s "candidate_vto_copy_14" 32 (fun _ => bf Cosine)
  sine : MemoryAs s "candidate_vto_copy_15" 32 (fun _ => bf Sine)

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

private abbrev positionNames := CandidateTrigSource.names

private theorem position_source :
    ProgramCorrespondence positionNames (ReferencePosition.Index.code 128).surfaceBody (slice targetBody 80 4) := by
  prove_gradient_correspondence

private theorem donor_layout :
    slice donorBody 80 57 ++ slice donorBody 137 49 = slice donorBody 80 106 := rfl

private theorem target_layout :
    slice targetBody 144 57 ++ slice targetBody 201 49 = slice targetBody 144 106 := rfl

attribute [local irreducible] relabel Kernels.candidate in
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
  have readPos : b.mem "candidate_vcat" 0 = Cell.mk .int 0 :=
    (relabel_mem positionNames pos.val "vcat" 0).trans (ReferencePosition.Index.first M 128 _ (by decide))
  obtain ⟨c, angles, firstAngle⟩ := AngleFrequency.candidate rest b
  have actualPos : c.mem "candidate_vcat" 0 = Cell.mk .int 0 :=
    (preserved M "candidate_vcat" 0 _ (by decide +kernel) _ _ angles.ran).trans readPos
  obtain ⟨d, trig, cos, sin⟩ := CandidateTrigonometry.execute rest c actualPos firstAngle
  have beforeProject := position.concat (angles.concat trig)
  have again : Prepared "candidate_" (relabel names.symm a) := (relabel_inverse names.symm u).symm ▸ packed
  obtain ⟨v, donor, values⟩ := ProjectedRun.candidate (primitive rest) Bool.false (relabel names.symm d)
    divisor (keep_packed beforeProject again (by decide +kernel))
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
      keep projected (by decide +kernel) cos, keep projected (by decide +kernel) sin⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateStem

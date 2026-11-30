import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotarySource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotarySource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotarySource.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotarySource.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection (executeWordsCandidate26)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared region write_frame keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidatePrepared (configured backend operandModel backend_agreement)
open CandidateRotarySource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private structure Operands (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region "candidate_" "vto_copy") 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (region "candidate_" "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region "candidate_" "vto_copy_2") 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s (region "candidate_" "vto_copy_3") 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (region "candidate_" "vto_copy_4") 512 (fun _ => bf ScoreWitness.keyLatent)

private structure Rotated (s : State Word) : Prop where
  queryHeads : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  latentKey : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  rawKey : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))

structure Ready (s : State Word) : Prop where
  queryHeads : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  latentKey : MemoryAs s "candidate_vto_copy_20" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  rawKey : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  keyWeight : MemoryAs s "candidate_vto_copy_16" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem layout (p : List ComputeStmt) :
    slice p 80 57 ++ (slice p 137 49 ++ (slice p 186 35 ++ slice p 221 35)) = slice p 80 176 := by
  unfold slice
  rw [← List.drop_drop (i := 35) (j := 186), ← List.take_add,
    ← List.drop_drop (i := 49) (j := 137), ← List.take_add,
    ← List.drop_drop (i := 57) (j := 80), ← List.take_add]

private theorem numeric_layout :
    slice donorBody 80 57 ++ (slice donorBody 137 8 ++
      (slice donorBody 145 41 ++ (slice donorBody 186 35 ++ slice donorBody 221 35))) =
        slice donorBody 80 176 := rfl

private theorem numeric (rest : Algebra Word) (s : State Word) (packed : Operands s) :
    ∃ t, Trace (model (operandModel rest)) former (slice donorBody 80 176) s t ∧ Rotated t := by
  let M := operandModel rest
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryCandidate.execute (configured rest) s
    packed.queryWeight packed.queryGain packed.queryHeads packed.tokens
  have keyProjection : MemoryAs s "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have cell := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨k, keyRun, keySaved, rawKey⟩ := executeWordsCandidate26 M former q
    (keep queryFrame (by decide) packed.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("candidate_vmm_2",147456)] q k := write_frame keySaved
  obtain ⟨n, normRun, latent, normFrame⟩ := KeyNormalization.candidate (configured rest) k rawKey
    (keep (queryFrame.append keyFrame) (by decide) packed.keyGain)
  have queryAfter := keep (keyFrame.append normFrame) (by decide) query
  have rawAfter := keep normFrame (by decide) rawKey
  obtain ⟨a, qRun, qRotary, qFrame⟩ :=
    local_mla_fa4_absorb_fwd.QueryRotary.candidate (configured rest) n queryAfter
  obtain ⟨t, kRun, kRotary, kFrame⟩ :=
    local_mla_fa4_absorb_fwd.KeyRotary.candidate (configured rest) a (keep qFrame (by decide) rawAfter)
  have rotations := qFrame.append kFrame
  exact ⟨t, pin (queryRun.concat (keyRun.concat (normRun.concat (qRun.concat kRun)))) numeric_layout,
    ⟨keep rotations (by decide) queryAfter, keep kFrame (by decide) qRotary,
      keep rotations (by decide) latent, kRotary, keep rotations (by decide) rawAfter⟩⟩

private abbrev prep := CandidatePreparationSource.names

private theorem port {s : State Word} {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (same : names.regions r = prep.regions r) (known : MemoryAs s r n word) :
    MemoryAs (relabel names.symm (relabel prep s)) r n word :=
  source_memory (names := names) same (target_memory (names := prep) rfl known)

private theorem prepared {s : State Word} (known : Prepared "candidate_" s) :
    Operands (relabel names.symm (relabel prep s)) :=
  ⟨port (by decide +kernel) known.tokens, port (by decide +kernel) known.queryWeight,
   port (by decide +kernel) known.queryGain, port (by decide +kernel) known.queryHeads,
   port (by decide +kernel) known.keyWeight, port (by decide +kernel) known.keyGain⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 256) s t ∧ Ready t := by
  let M := backend rest
  obtain ⟨p, first, known⟩ := CandidatePrepared.execute rest s inputs
  let a := relabel prep p
  obtain ⟨b, ran, rotated⟩ := numeric rest (relabel names.symm a) (prepared known)
  have numerical : Trace M former (slice donorBody 80 176) (relabel names.symm a) b :=
    Eq.mp (congrArg (fun op => Trace op former (slice donorBody 80 176) (relabel names.symm a) b)
      (backend_agreement rest)) ran
  have bindings := join CandidateRotarySource.Query.correspondence (join CandidateRotarySource.Key.correspondence
    (join CandidateRotarySource.QueryRotary.correspondence CandidateRotarySource.KeyRotary.correspondence))
  have caps := append (CandidateRotarySource.Query.bounded M) (append (CandidateRotarySource.Key.bounded M)
    (append (CandidateRotarySource.QueryRotary.bounded M) (CandidateRotarySource.KeyRotary.bounded M)))
  have projected := transfer M _ _ a b (layout donorBody ▸ layout targetBody ▸ bindings)
    (layout donorBody ▸ caps) numerical
  exact ⟨relabel names b, concatenate_prefix (body := targetBody) (offset := 80) (count := 176) first projected,
    ⟨target_memory (names := names) (by decide +kernel) rotated.queryHeads,
      target_memory (names := names) (by decide +kernel) rotated.queryRotary,
      target_memory (names := names) (by decide +kernel) rotated.latentKey,
      target_memory (names := names) (by decide +kernel) rotated.keyRotary,
      target_memory (names := names) (by decide +kernel) rotated.rawKey,
      local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep projected (by decide +kernel)
        (target_memory (names := prep) (by decide +kernel) known.keyHeads),
      local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep projected (by decide +kernel)
        (target_memory (names := prep) (by decide +kernel) known.outputWeight)⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateRotary

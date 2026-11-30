import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateUpstream
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16 fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment size)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidatePacking (keep_score)
open CandidateProbabilities (Data Wide pPort wPort qPort kPort)

noncomputable section
set_option maxRecDepth 36500
set_option maxHeartbeats 3800000

abbrev machine (rest : Algebra Word) := backend (withBf16Add rest)
private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody

abbrev values (s : State Word) := MemoryAs s "candidate_vbmm_1" 131072 (fun _ => bf plus16)
abbrev upstream (s : State Word) := MemoryAs s "candidate_vmm_4" 131072 (fun _ => bf plus16)
abbrev coefficients (s : State Word) := MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => bf one16)

structure Active (s : State Word) : Prop where
  first : Data .first s
  middle : Data .middle s
  last : Data .last s
  baseValues : values s
  gradient : upstream s
  norm : coefficients s

theorem keep_wide {M : Algebra Word} {s t : State Word} {program : List ComputeStmt}
    {seg : Segment} {q : Bool} (ran : Trace M limits program s t)
    (readonly : program.all (avoids (if q then qPort seg else kPort seg)) = Bool.true)
    (data : Wide s seg q) : Wide t seg q := by
  intro i hi
  obtain ⟨v, word, lane⟩ := data i hi
  exact ⟨v, (preserved M _ i program readonly s t ran.ran).trans word, lane⟩

theorem keep_phase {M : Algebra Word} {s t : State Word} {program : List ComputeStmt}
    {seg : Segment} (ran : Trace M limits program s t)
    (p : program.all (avoids (pPort seg)) = Bool.true)
    (w : program.all (avoids (wPort seg)) = Bool.true)
    (q : program.all (avoids (qPort seg)) = Bool.true)
    (k : program.all (avoids (kPort seg)) = Bool.true)
    (data : Data seg s) : Data seg t :=
  ⟨keep ran p data.probability, keep ran w data.weights, keep_wide ran q data.query,
    keep_wide ran k data.key⟩

private abbrev chunk (start count : Nat) := (body.drop start).take count

private theorem probability_layout :
    chunk 338 52 ++ (chunk 390 52 ++ (chunk 442 52 ++ chunk 494 8)) = chunk 338 164 := rfl

attribute [local irreducible] Kernels.candidate in
theorem after_pack (rest : Algebra Word) (s : State Word) (data : CandidatePacking.Packed s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (chunk 338 164) s t ∧ Active t := by
  let cfg := withBf16Add rest
  obtain ⟨b, first, x⟩ := CandidateProbabilities.execute cfg .first s data.query data.key
  have q := keep_score first (by decide +kernel) data.query
  have k := keep_score first (by decide +kernel) data.key
  obtain ⟨c, middle, y⟩ := CandidateProbabilities.execute cfg .middle b q k
  obtain ⟨d, last, z⟩ := CandidateProbabilities.execute cfg .last c
    (keep_score middle (by decide +kernel) q) (keep_score middle (by decide +kernel) k)
  have phaseRun := first.concat (middle.concat last)
  obtain ⟨t, up, grad⟩ := CandidateUpstream.execute cfg d (keep phaseRun (by decide +kernel) gradient)
    (keep phaseRun (by decide +kernel) data.output)
  have later := middle.concat (last.concat up)
  have afterMiddle := last.concat up
  have through := first.concat later
  exact ⟨t, pin through probability_layout,
    ⟨keep_phase later (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x,
      keep_phase afterMiddle (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) y,
      keep_phase up (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z,
      keep through (by decide +kernel) data.values, grad, keep through (by decide +kernel) data.normalized⟩⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (body.take 502) s t ∧ Active t := by
  obtain ⟨a, pack, data⟩ := CandidatePacking.execute (withBf16Add rest) s input
  obtain ⟨t, remaining, result⟩ := after_pack rest a data (keep pack (by decide +kernel) gradient)
  exact ⟨t, concatenate_prefix (body := body) (offset := 338) (count := 164) pack remaining, result⟩

#axiomsClean after_pack
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation

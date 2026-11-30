import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateUpstream
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateActivation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16 fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment size)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateProbabilities (Data Wide pPort wPort qPort kPort)

noncomputable section
set_option maxRecDepth 36500
set_option maxHeartbeats 3800000

abbrev machine (rest : Algebra Word) := backend (withBf16Add rest)
private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody

abbrev values (s : State Word) := MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
abbrev upstream (s : State Word) := MemoryAs s "candidate_vmm_4" 262144 (fun _ => bf plus16)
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

#axiomsClean keep_wide
#axiomsClean keep_phase
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateActivation

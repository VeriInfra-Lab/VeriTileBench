import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateJoins
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.RotarySource.Sum
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.RotarySource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateHeadGradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.RotaryBackwardReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.AddHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.SelectGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateHeadGradients
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord one16 sixteen16 sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_hd256_absorb_dx
open Arithmetic (withBf16Add withBf16Negate)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 10500000

private abbrev machine := GradientModel.candidate
private abbrev base (rest : Algebra Word) := withBf16Negate (GradientModel.withLiterals rest)
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev slice (start len : Nat) := (body.drop start).take len

open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16)
private theorem fromDot {rest : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (ran : Trace (CandidateArithmetic.backend (base rest)) caps c s t) :
    Trace (machine rest) caps c s t :=
  Eq.mpr (congrArg (fun M => Trace M caps c s t) (BackendAgreement.gradient_model rest)) ran

private theorem fromPoint {rest : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (ran : Trace (local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward.backend
      (CandidateArithmetic.backwardRest (base rest))) caps c s t) :
    Trace (machine rest) caps c s t :=
  fromDot (Eq.mp (congrArg (fun M => Trace M caps c s t) (CandidateArithmetic.backward_model (base rest))) ran)

structure Ready (s : State Word) : Prop where
  saved : CandidateProbabilities.Ready s
  heads : Zero16 s "candidate_vselect_backward" 65536
  key : Zero16 s "candidate_vadd_16" 16384
  query : Zero16 s "candidate_vcat_5" 524288

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine rest) caps (body.take 662) (job.initial WitnessInput.sample) t ∧ Ready t := by
  let names := RotarySource.names
  let cfg := CandidateArithmetic.backwardRest (base rest)
  let dot := CandidateArithmetic.dotRest (base rest)
  obtain ⟨s, raw, joined⟩ := CandidateJoins.execute (base rest) job
  have front := fromDot (rest := rest) raw
  obtain ⟨a0, orig, sum⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage687.execute_zero
    (GradientModel.withLiterals rest) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vcat_8") (by decide +kernel) joined.keyHead)
  have r1 := fromDot (rest := rest) (RotarySource.Sum.transport _ s a0 orig)
  let a := relabel names a0
  have narrow : Zero16 a "candidate_vsum_1" 16384 :=
    target_memory (names := names) (source := "candidate_vsum_3") (by decide +kernel) sum
  obtain ⟨b, rb, vb⟩ := CandidateHeadGradientWords.execute dot .value a
    (keep r1 (by decide +kernel) joined.valueHead) (keep r1 (by decide +kernel) joined.saved.keyHeads)
  have r2 := fromDot (rest := rest) rb
  have throughB := r1.concat r2
  obtain ⟨c, rc, kc⟩ := CandidateHeadGradientWords.execute dot .key b
    (keep throughB (by decide +kernel) joined.keyHead) (keep throughB (by decide +kernel) joined.saved.keyHeads)
  have r3 := fromDot (rest := rest) rc
  obtain ⟨d, rd, heads⟩ := CandidatePointwise.AddHeads.execute cfg c (keep r3 (by decide +kernel) vb) kc
  have r4 := fromPoint (rest := rest) rd
  obtain ⟨e, re, selected⟩ := CandidatePointwise.SelectGradient.execute (withBf16Add cfg) d heads
  have r5 := fromPoint (rest := rest) re
  have middle := r2.concat (r3.concat (r4.concat r5))
  have ready := r1.concat middle
  obtain ⟨t, rt, key, query⟩ := RotaryBackwardReplay.execute (GradientModel.withLiterals rest) (relabel names.symm e)
    (source_memory (names := names) (source := "candidate_vsum_3") (by decide +kernel)
      (keep middle (by decide +kernel) narrow))
    (source_memory (names := names) (source := "candidate_vcat_7") (by decide +kernel)
      (keep ready (by decide +kernel) joined.queryHead))
  have r6 := RotarySource.Rotary.transport (machine rest) e t rt
  have tail := ready.concat r6
  exact ⟨_, pin (front.concat tail) (by rfl),
    CandidateDerivatives.carryReady tail (by decide +kernel) joined.saved,
    keep r6 (by decide +kernel) selected,
    target_memory (names := names) (source := "candidate_vadd_19") (by decide +kernel) key,
    target_memory (names := names) (source := "candidate_vcat_11") (by decide +kernel) query⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateHeadGradients

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateRotationTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateOperandSource.Weights
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateOperandSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateOperandSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForwardSource.RotateQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForwardSource.RotateKey
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForwardSource.ProjectAndPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForwardSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForwardSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForwardSource.Join
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.CandidateForward
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand rotaryOperand)
noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 16000000
private abbrev p := CandidateOperandSource.names
abbrev names := CandidateForwardSource.names
private abbrev donor := CandidateOperandSource.donorBody
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev slice (code : List ComputeStmt) (i n : Nat) := (code.drop i).take n
private theorem pull {s : State Word} {a b : RegionName} {n : Nat} {f : Nat → Cell Word}
    (same : names.regions b = p.regions a) (data : MemoryAs s a n f) :
    MemoryAs (relabel names.symm (relabel p s)) b n f :=
  source_memory (names := names) same (target_memory (names := p) rfl data)

theorem initial (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ a, Trace (model rest) caps (body.take 186) s a ∧ local_mla_fa4_te_rope_absorb_fwd.CandidateProjected.Result (relabel names.symm a) := by
  have start : Inputs (relabel p.symm s) :=
    ⟨source_memory (names := p) (by decide +kernel) inputs.wq,
     source_memory (names := p) (by decide +kernel) inputs.gq,
     source_memory (names := p) (by decide +kernel) inputs.projQ,
     source_memory (names := p) (by decide +kernel) inputs.wk,
     source_memory (names := p) (by decide +kernel) inputs.gk,
     source_memory (names := p) (by decide +kernel) inputs.projK,
     source_memory (names := p) (by decide +kernel) inputs.wo,
     source_memory (names := p) (by decide +kernel) inputs.tokens⟩
  obtain ⟨t, original, words⟩ := local_mla_fa4_absorb_wgrad.CandidateRotary.execute (scoreOperand rest) (relabel p.symm s) start
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at original
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at original
  have layout : donor.take 186 ++ slice donor 186 70 = donor.take 256 := rfl
  obtain ⟨a, first, last⟩ := split (pin original layout.symm)
  have recover {r : RegionName} {n : Nat} {f : Nat → Cell Word} (unchanged : (slice donor 186 70).all (avoids r) = Bool.true)
      (data : MemoryAs t r n f) : MemoryAs a r n f :=
    fun i hi => (preserved (model rest) r i _ unchanged a t last.ran).symm.trans (data i hi)
  have actual : Trace (model rest) caps (body.take 186) s (relabel p a) := by
    open CandidateOperandSource in
      have cut : slice donor 0 80 ++ (slice donor 80 57 ++ slice donor 137 49) = donor.take 186 := rfl
      exact pin (transfer _ _ _ s a (join Weights.correspondence (join Query.correspondence Key.correspondence))
        (FP.AbsorbCandidateBounds.append (Weights.bounded _) (FP.AbsorbCandidateBounds.append (Query.bounded _) (Key.bounded _)))
        (pin first cut.symm)) (by rfl)
  exact ⟨_, actual, ⟨pull (by decide +kernel) (recover (by decide +kernel) words.queryHeads),
    pull (by decide +kernel) (recover (by decide +kernel) words.rawKey),
    pull (by decide +kernel) (recover (by decide +kernel) words.latentKey),
    pull (by decide +kernel) (recover (by decide +kernel) words.keyWeight),
    pull (by decide +kernel) (recover (by decide +kernel) words.outputWeight)⟩⟩

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (upstream : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient s) :
    ∃ t, Trace (model rest) caps (body.take 471) s (relabel names t) ∧ local_mla_fa4_te_rope_absorb_dx.CandidateForward.Ready t := by
  obtain ⟨a, pre, projected⟩ := initial rest s inputs
  let cfg := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.candidateSeed (rotaryOperand rest)
  obtain ⟨b, rotate, early⟩ := local_mla_fa4_te_rope_absorb_dx.CandidateRotationTrace.execute cfg (relabel names.symm a) projected
  have incoming : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient (relabel names.symm a) :=
    source_memory (names := names) (by decide +kernel) (keep pre (by decide +kernel) upstream)
  obtain ⟨c, heads, packed⟩ := local_mla_fa4_te_rope_absorb_dx.CandidatePacked.afterRotation cfg b early (keep rotate (by decide +kernel) incoming)
  obtain ⟨t, attention, ready⟩ := local_mla_fa4_te_rope_absorb_dx.CandidateForward.execute rest c packed
  open CandidateForwardSource in
    let M := model rest
    have all : Trace M former (slice donorBody 186 285) (relabel names.symm a) t :=
      pin (rotate.concat (heads.concat attention)) (by rfl)
    have layout : slice donorBody 186 70 ++ (slice donorBody 256 45 ++ (slice donorBody 301 26 ++
        (slice donorBody 327 67 ++ (slice donorBody 394 67 ++ slice donorBody 461 10)))) = slice donorBody 186 285 := rfl
    have actual := transfer M _ _ a t
      (join RotateQuery.correspondence (join RotateKey.correspondence (join ProjectAndPack.correspondence
        (join First.correspondence (join Second.correspondence Join.correspondence)))))
      (FP.AbsorbCandidateBounds.append (RotateQuery.bounded M) (FP.AbsorbCandidateBounds.append (RotateKey.bounded M)
        (FP.AbsorbCandidateBounds.append (ProjectAndPack.bounded M) (FP.AbsorbCandidateBounds.append (First.bounded M)
          (FP.AbsorbCandidateBounds.append (Second.bounded M) (Join.bounded M)))))) (pin all layout.symm)
    exact ⟨t, pin (pre.concat actual) (by rfl), ready⟩
#axiomsClean initial
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.CandidateForward

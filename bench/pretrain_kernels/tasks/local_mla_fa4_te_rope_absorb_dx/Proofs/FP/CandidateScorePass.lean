import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.NumericalModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePacked
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.FirstHeadsSource.Widen
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.FirstDotSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SecondHeadsSource.Widen
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SecondDotSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.FirstGradientHeadsSource.Widen
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.FirstGradientDotSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SecondGradientHeadsSource.Widen
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SecondGradientDotSource.Scores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateScorePass
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_te_rope_nonabsorb_wgrad
open StandardPack (Head16 Head32 keep16 keep32)
open DonorCandidateScores (at_query at_wide)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 13000000
private abbrev former := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
private abbrev donor := local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev piece (src : List ComputeStmt) (x n : Nat) := (src.drop x).take n
inductive Pass where
  | first | second | firstGradient | secondGradient
def start : Pass → Nat
  | .first => 327
  | .second => 394
  | .firstGradient => 471
  | .secondGradient => 594

def scoreStart : Pass → Nat
  | .first => 337
  | .second => 404
  | .firstGradient => 496
  | .secondGradient => 619

def wideQ : Pass → RegionName
  | .first => "candidate_vto_copy_38"
  | .second => "candidate_vto_copy_41"
  | .firstGradient => "candidate_vto_copy_44"
  | .secondGradient => "candidate_vto_copy_52"

def wideK : Pass → RegionName
  | .first => "candidate_vto_copy_39"
  | .second => "candidate_vto_copy_42"
  | .firstGradient => "candidate_vto_copy_45"
  | .secondGradient => "candidate_vto_copy_53"

def masked : Pass → RegionName
  | .first => "candidate_vmasked_fill_4"
  | .second => "candidate_vmasked_fill_5"
  | .firstGradient => "candidate_vmasked_fill_6"
  | .secondGradient => "candidate_vmasked_fill_7"

def headNames : Pass → Renaming
  | .first => FirstHeadsSource.names
  | .second => SecondHeadsSource.names
  | .firstGradient => FirstGradientHeadsSource.names
  | .secondGradient => SecondGradientHeadsSource.names

def dotNames : Pass → Renaming
  | .first => FirstDotSource.names
  | .second => SecondDotSource.names
  | .firstGradient => FirstGradientDotSource.names
  | .secondGradient => SecondGradientDotSource.names


private def later : Pass → Bool
  | .second | .secondGradient => Bool.true
  | _ => Bool.false
private def sourceStart (late : Bool) : Nat := if late then 330 else 274
private def leftPort (late : Bool) : RegionName := if late then "candidate_vto_copy_23" else "candidate_vto_copy_20"
private def rightPort (late : Bool) : RegionName := if late then "candidate_vto_copy_24" else "candidate_vto_copy_21"

private theorem widenWords (P : Algebra Word) (late : Bool) (s : State Word)
    (q : Head16 s "candidate_vcat_2" 393216 Bool.true) (k : Head16 s "candidate_vcat_3" 393216 Bool.false) :
    ∃ t, Trace (model P) former (piece donor (sourceStart late) 10) s t ∧
      Head32 t (leftPort late) 196608 Bool.true ∧ Head32 t (rightPort late) 196608 Bool.false := by
  cases late
  · obtain ⟨a, first, wide⟩ := StandardWiden.stage_53 P former s q (by decide +kernel) (by decide +kernel)
    obtain ⟨t, last, other⟩ := StandardWiden.stage_54 P former a (keep16 first (by decide +kernel) k) (by decide +kernel) (by decide +kernel)
    exact ⟨t, pin (first.concat last) (by rfl), keep32 last (by decide +kernel) wide, other⟩
  · obtain ⟨a, first, wide⟩ := StandardWiden.stage_64 P former s q (by decide +kernel) (by decide +kernel)
    obtain ⟨t, last, other⟩ := StandardWiden.stage_65 P former a (keep16 first (by decide +kernel) k) (by decide +kernel) (by decide +kernel)
    exact ⟨t, pin (first.concat last) (by rfl), keep32 last (by decide +kernel) wide, other⟩

private theorem donorScores (cfg : Algebra Word) (s : State Word)
    (q : Head32 s "candidate_vto_copy_23" 196608 Bool.true)
    (k : Head32 s "candidate_vto_copy_24" 196608 Bool.false) :
    ∃ t, Trace (model (witnessRest cfg)) former (piece donor 340 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
  obtain ⟨a, dot, _, v⟩ := StandardScoreDot.run66 (witnessRest cfg) former s q k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, score, masked, _⟩ := candidateSecondScore cfg former (covered (by decide +kernel)) a v
  exact ⟨t, pin (dot.concat score) (by rfl), masked⟩

private abbrev cfg (rest : Algebra Word) :=
  profile (withSincos (withKeyWidth (Models.candidateSeed (NumericalModel.rotaryOperand rest))))

theorem widen (rest : Algebra Word) (pass : Pass) (s : State Word)
    (q : Head16 s "candidate_vcat_3" 393216 Bool.true) (k : Head16 s "candidate_vcat_4" 393216 Bool.false) :
    ∃ t, Trace (NumericalModel.model rest) caps (piece body (start pass) 10) s t ∧
      Head32 t (wideQ pass) 196608 Bool.true ∧ Head32 t (wideK pass) 196608 Bool.false := by
  let n := headNames pass
  have qName : n.symm.regions "candidate_vcat_3" = "candidate_vcat_2" := by cases pass <;> decide +kernel
  have kName : n.symm.regions "candidate_vcat_4" = "candidate_vcat_3" := by cases pass <;> decide +kernel
  obtain ⟨t, ran, qWord, kWord⟩ := widenWords (witnessRest (cfg rest)) (later pass) (relabel n.symm s)
    (at_query qName q) (at_query kName k)
  have actual : Trace (NumericalModel.model rest) caps (piece body (start pass) 10) s (relabel n t) := by
    cases pass
    · exact FirstHeadsSource.Widen.transport _ s t ran
    · exact SecondHeadsSource.Widen.transport _ s t ran
    · exact FirstGradientHeadsSource.Widen.transport _ s t ran
    · exact SecondGradientHeadsSource.Widen.transport _ s t ran
  exact ⟨_, actual, at_wide (m := n) (by cases pass <;> decide +kernel) qWord,
    at_wide (m := n) (by cases pass <;> decide +kernel) kWord⟩

theorem scores (rest : Algebra Word) (pass : Pass) (s : State Word)
    (q : Head32 s (wideQ pass) 196608 Bool.true) (k : Head32 s (wideK pass) 196608 Bool.false) :
    ∃ t, Trace (NumericalModel.model rest) caps (piece body (scoreStart pass) 26) s t ∧
      MemoryAs t (masked pass) 131072 (fun i => fp (newCausalWord i)) := by
  let n := dotNames pass
  have qName : n.symm.regions (wideQ pass) = "candidate_vto_copy_23" := by cases pass <;> decide +kernel
  have kName : n.symm.regions (wideK pass) = "candidate_vto_copy_24" := by cases pass <;> decide +kernel
  obtain ⟨t, ran, words⟩ := donorScores (cfg rest) (relabel n.symm s) (at_wide qName q) (at_wide kName k)
  have actual : Trace (NumericalModel.model rest) caps (piece body (scoreStart pass) 26) s (relabel n t) := by
    cases pass
    · exact FirstDotSource.Scores.transport _ s t ran
    · exact SecondDotSource.Scores.transport _ s t ran
    · exact FirstGradientDotSource.Scores.transport _ s t ran
    · exact SecondGradientDotSource.Scores.transport _ s t ran
  exact ⟨_, actual, target_memory (names := n) (by cases pass <;> decide +kernel) words⟩
#axiomsClean widen
#axiomsClean scores
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateScorePass

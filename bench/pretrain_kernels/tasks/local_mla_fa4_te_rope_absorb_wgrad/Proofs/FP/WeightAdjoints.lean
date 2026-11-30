import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateReversePhase
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightAdjointSource.FirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightAdjointSource.FirstProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightAdjointSource.SecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightAdjointSource.SecondProduct
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightAdjoints
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (keep16)
open local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores (at_query)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_absorb_dx.CandidateReversePhase (Inputs KeyPart ValuePart prepare keyValue)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model)
open WeightAdjointSource (names former limits donorBody targetBody slice)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
private abbrev f := CandidateForward.names
private abbrev oldCode :=
  slice donorBody 471 86 ++ (slice donorBody 571 23 ++ (slice donorBody 594 86 ++ slice donorBody 694 23))
private theorem trimmed (rest : Algebra Word) (s : State Word) (fields : Inputs s) :
    ∃ t, Trace (model rest) former oldCode s t ∧
      KeyPart .first t ∧ ValuePart .first t ∧ KeyPart .second t ∧ ValuePart .second t := by
  obtain ⟨a, first, left⟩ := prepare rest .first s fields
  obtain ⟨b, firstDots, lk, lv⟩ := keyValue rest .first a left
  have pass := first.concat firstDots
  have again : Inputs b := ⟨keep16 pass (by decide +kernel) fields.query, keep16 pass (by decide +kernel) fields.key,
    keep pass (by decide +kernel) fields.values, keep pass (by decide +kernel) fields.gradient,
    keep pass (by decide +kernel) fields.output, keep pass (by decide +kernel) fields.logs⟩
  obtain ⟨c, second, right⟩ := prepare rest .second b again
  obtain ⟨t, secondDots, rk, rv⟩ := keyValue rest .second c right
  have later := second.concat secondDots
  exact ⟨t, first.concat (firstDots.concat later), keep later (by decide +kernel) lk, keep later (by decide +kernel) lv, rk, rv⟩

private theorem pull {s : State Word} {a b : RegionName} {n : Nat} {g : Nat → Cell Word}
    (same : names.regions b = f.regions a) (data : MemoryAs s a n g) :
    MemoryAs (relabel names.symm (relabel f s)) b n g :=
  source_memory (names := names) same (target_memory (names := f) rfl data)

structure Ready (s : State Word) : Prop where
  firstKey : MemoryAs s "candidate_vto_copy_51" 196608 (fun _ => bf plus16)
  firstValue : MemoryAs s "candidate_vto_copy_52" 131072 (fun _ => bf plus16)
  secondKey : MemoryAs s "candidate_vto_copy_59" 196608 (fun _ => bf plus16)
  secondValue : MemoryAs s "candidate_vto_copy_60" 131072 (fun _ => bf plus16)
  latent : MemoryAs s "candidate_vto_copy_24" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

theorem execute (rest : Algebra Word) (s : State Word) (ready : local_mla_fa4_te_rope_absorb_dx.CandidateForward.Ready s) :
    ∃ t, Trace (model rest) limits (slice targetBody 471 218) (relabel f s) t ∧ Ready t := by
  have fields : Inputs (relabel names.symm (relabel f s)) :=
    ⟨at_query (m := names.symm) (by decide +kernel) (at_query (m := f) rfl ready.packed.query),
     at_query (m := names.symm) (by decide +kernel) (at_query (m := f) rfl ready.packed.key),
     pull (by decide +kernel) ready.packed.values, pull (by decide +kernel) ready.packed.gradient,
     pull (by decide +kernel) ready.values,
     pull (by decide +kernel) (local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.normalizers s ready.normalizers)⟩
  obtain ⟨t, old, lk, lv, rk, rv⟩ := trimmed rest _ fields
  open WeightAdjointSource in
    have code := join FirstScores.correspondence (join FirstProduct.correspondence (join SecondScores.correspondence SecondProduct.correspondence))
    have space := FP.AbsorbCandidateBounds.append (FirstScores.bounded (model rest)) (FP.AbsorbCandidateBounds.append
      (FirstProduct.bounded (model rest)) (FP.AbsorbCandidateBounds.append (SecondScores.bounded (model rest)) (SecondProduct.bounded (model rest))))
    have ran : Trace (model rest) limits (slice targetBody 471 218) (relabel f s) (relabel names t) :=
      pin (transfer _ _ _ (relabel f s) t code space old) (by rfl)
    exact ⟨_, ran, ⟨target_memory (names := names) (by decide +kernel) lk, target_memory (names := names) (by decide +kernel) lv,
      target_memory (names := names) (by decide +kernel) rk, target_memory (names := names) (by decide +kernel) rv,
      keep ran (by decide +kernel) (target_memory (names := f) (by decide +kernel) ready.packed.projected.normalized)⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightAdjoints

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.NumericalModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SavedInputsSource.Weights
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SavedInputsSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SavedInputsSource.Key
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.SavedInputWords
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen16 sixteen32 inverse16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open NumericalModel (model scoreOperand)
open SavedInputsSource (names targetBody donorBody limits former slice)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 17500000
structure Saved (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyInput : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => fp sixteen32)
  keyNorm : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  queryWeight : MemoryAs s "candidate_vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))

theorem read (rest : Algebra Word) (s t : State Word) (inputs : Inputs s)
    (actual : Trace (model rest) limits (targetBody.take 186) s t) : Saved t := by
  let x := relabel names.symm s
  have raw : Inputs x :=
    ⟨source_memory (names := names) (by decide +kernel) inputs.wq,
     source_memory (names := names) (by decide +kernel) inputs.gq,
     source_memory (names := names) (by decide +kernel) inputs.projQ,
     source_memory (names := names) (by decide +kernel) inputs.wk,
     source_memory (names := names) (by decide +kernel) inputs.gk,
     source_memory (names := names) (by decide +kernel) inputs.projK,
     source_memory (names := names) (by decide +kernel) inputs.wo,
     source_memory (names := names) (by decide +kernel) inputs.tokens⟩
  let M := scoreOperand rest
  obtain ⟨b, whole, source⟩ := local_mla_fa4_absorb_dx.CandidatePrelude.execute (local_mla_fa4_absorb_dx.CandidateScores.argument M) x raw
  have saved := local_mla_fa4_absorb_dx.CandidateSaved.retain M x b raw whole source
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at whole
  rw [NumericalModel.scores rest] at whole
  have layout : donorBody.take 186 ++ slice donorBody 186 70 = donorBody.take 256 := rfl
  obtain ⟨a, pre, suffix⟩ := split (pin whole layout.symm)
  have before {r : RegionName} {n : Nat} {f : Nat → Cell Word}
      (unchanged : (slice donorBody 186 70).all (avoids r) = Bool.true) (readback : MemoryAs b r n f) : MemoryAs a r n f :=
    fun i hi => (preserved (model rest) r i _ unchanged a b suffix.ran).symm.trans (readback i hi)
  open SavedInputsSource in
    have splitFront : slice donorBody 0 80 ++ (slice donorBody 80 57 ++ slice donorBody 137 49) = donorBody.take 186 := rfl
    have checked : Trace (model rest) limits (targetBody.take 186) s (relabel names a) :=
      pin (transfer _ _ _ s a (join Weights.correspondence (join Query.correspondence Key.correspondence))
        (FP.AbsorbCandidateBounds.append (Weights.bounded _) (FP.AbsorbCandidateBounds.append (Query.bounded _) (Key.bounded _)))
        (pin pre splitFront.symm)) (by rfl)
    have same := Option.some.inj (checked.ran.symm.trans actual.ran)
    subst t
    exact ⟨target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.queryInput),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.queryNorm),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.keyInput),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.keyNorm),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.queryGain),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.keyGain),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.queryWeight),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.queryHeads),
      target_memory (names := names) (by decide +kernel) (before (by decide +kernel) saved.keyWeight)⟩

theorem afterForward (rest : Algebra Word) (s t : State Word) (inputs : Inputs s)
    (actual : Trace (model rest) limits (targetBody.take 471) s t) : Saved t := by
  have layout : targetBody.take 186 ++ slice targetBody 186 285 = targetBody.take 471 := rfl
  obtain ⟨a, start, tail⟩ := split (pin actual layout.symm)
  have saved := read rest s a inputs start
  exact ⟨keep tail (by decide +kernel) saved.queryInput,
    keep tail (by decide +kernel) saved.queryNorm,
    keep tail (by decide +kernel) saved.keyInput,
    keep tail (by decide +kernel) saved.keyNorm,
    keep tail (by decide +kernel) saved.queryGain,
    keep tail (by decide +kernel) saved.keyGain,
    keep tail (by decide +kernel) saved.queryWeight,
    keep tail (by decide +kernel) saved.queryHeads,
    keep tail (by decide +kernel) saved.keyWeight⟩
#axiomsClean read
#axiomsClean afterForward
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.SavedInputWords

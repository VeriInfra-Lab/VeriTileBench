import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateHeadAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparsePrefixReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRotaryGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateHeadProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
attribute [local irreducible] relabel

private abbrev limits := BufferBounds.bounds
private abbrev body := CandidatePair.targetBody
private abbrev args (rest : Algebra Word) := withBf16Add (withBf16Negate rest)
abbrev machine (rest : Algebra Word) := local_mla_fa4_absorb_dx.CandidateScores.backend (args rest)

private theorem keep {M : Algebra Word} {bounds : RegionName → Nat} {src : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M bounds src s t)
    (frame : src.all (avoids r) = Bool.true) (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i _ frame s t ran.ran).trans (data i hi)

structure Ready (s : State Word) : Prop where
  heads : MemoryAs s "candidate_vadd_14" 131072 (fun i => bf (SparseCandidateLatentDot.resultWord (i / 512)))
  key : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (machine rest) limits (body.take 706) s t ∧ Ready t := by
  let base := args rest
  obtain ⟨a, start, saved⟩ := SparseQueryComputation.candidate
    (local_mla_fa4_absorb_dx.CandidateScores.argument base) s input
  have coeff : local_mla_fa4_absorb_dx.CandidateHeadGradientWords.Coefficients a := by
    have value := target_memory (names := CandidateOverflowPrefix.names) (target := "candidate_vto_copy_5")
      (by decide +kernel) saved.keyHeads
    rwa [relabel_inverse] at value
  obtain ⟨j, front, joined⟩ := SparseCandidateJoined.candidate base s input dy
  have weights := SparsePrefixReadback.carry (body := body) (start := 256) (count := 431) start front
    "candidate_vto_copy_5" (by decide +kernel) coeff
  let names := CandidatePair.names
  let seed := relabel names.symm j
  have k : MemoryAs seed "candidate_vcat_8" 393216 (fun _ => bf plus16) :=
    source_memory (names := names) (by decide +kernel) joined.key
  have c : local_mla_fa4_absorb_dx.CandidateHeadGradientWords.Coefficients seed :=
    source_memory (names := names) (by decide +kernel) weights
  obtain ⟨u, sumRun, key⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage687.execute_zero rest seed k
  have sumTrace : Trace (machine rest) CandidatePair.former ((CandidatePair.donorBody.drop 687).take 6) seed u :=
    Eq.mpr (congrArg (fun M => Trace M CandidatePair.former ((CandidatePair.donorBody.drop 687).take 6) seed u)
      (local_mla_fa4_hd256_absorb_dx.BackendAgreement.candidate_models base)) sumRun
  obtain ⟨v, keyRun, dk⟩ := local_mla_fa4_absorb_dx.CandidateHeadGradientWords.execute base .key u
    (keep sumTrace (by decide +kernel) k) (keep sumTrace (by decide +kernel) c)
  have both := local_mla_fa4_absorb_dx.CandidateRotaryGradient.stitch 687 6 4 sumTrace keyRun
  have actual := SparseTraceSlice.transfer (machine rest) CandidatePair.correspondence (CandidatePair.bounded _)
    687 10 j v both
  let p := relabel names v
  have sum : MemoryAs p "candidate_vsum_3" 16384 (fun _ => bf plus16) :=
    target_memory (names := names) (by decide +kernel) (keep keyRun (by decide +kernel) key)
  have zero : MemoryAs p "candidate_vbmm_20" 131072 (fun _ => bf plus16) :=
    target_memory (names := names) (by decide +kernel) dk
  obtain ⟨t, dot, prod⟩ := SparseCandidateLatentDot.execute base p
    (keep actual (by decide +kernel) joined.value) (keep actual (by decide +kernel) weights)
  obtain ⟨last, sumWide, result⟩ := SparseCandidateHeadAdd.execute rest t
    (keep dot (by decide +kernel) zero) prod
  have add : Trace (machine rest) limits ((body.drop 701).take 5) t last :=
    Eq.mpr (congrArg (fun M => Trace M limits ((body.drop 701).take 5) t last)
      (local_mla_fa4_hd256_absorb_dx.BackendAgreement.candidate_models base)) sumWide
  have a697 := concatenate_prefix (body := body) (offset := 687) (count := 10) front actual
  have a701 := concatenate_prefix (body := body) (offset := 697) (count := 4) a697 dot
  exact ⟨last, concatenate_prefix (body := body) (offset := 701) (count := 5) a701 add,
    ⟨result, keep (dot.concat add) (by decide +kernel) sum,
      keep (actual.concat (dot.concat add)) (by decide +kernel) joined.query⟩⟩

#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateHeadProjection

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateCastDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseCastSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseCastSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseValueCastSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseValueCastSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradientInputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_reuse_sink_dsink
open ReuseCastSource (targetBody slice limits)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6000000

private abbrev firstNames := ReuseCastSource.names
private abbrev lastNames := ReuseValueCastSource.names

def start : Sequence → Nat
  | .first => 518
  | .second => 641

def queryPort : Sequence → RegionName
  | .first => "candidate_vto_copy_34"
  | .second => "candidate_vto_copy_43"

def keyPort : Sequence → RegionName
  | .first => "candidate_vto_copy_35"
  | .second => "candidate_vto_copy_44"

def valuePort : Sequence → RegionName
  | .first => "candidate_vto_copy_36"
  | .second => "candidate_vto_copy_45"

def upstreamPort : Sequence → RegionName
  | .first => "candidate_vto_copy_37"
  | .second => "candidate_vto_copy_46"

def outputPort : Sequence → RegionName
  | .first => "candidate_vto_copy_38"
  | .second => "candidate_vto_copy_47"

abbrev HeadWords (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 524288 (fun i => bf (headLane query (decide (i % 256 = 0))))

abbrev WideHeads (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 262144 (fun i => fp (headLane32 query (decide (i % 256 = 0))))

abbrev Zeros (s : State Word) (r : RegionName) := MemoryAs s r 524288 (fun _ => bf plus16)
abbrev WideZeros (s : State Word) (r : RegionName) := MemoryAs s r 262144 (fun _ => fp zero32)

structure Inputs (s : State Word) : Prop where
  query : HeadWords s "candidate_vcat_6" Bool.true
  key : HeadWords s "candidate_vcat_7" Bool.false
  value : Zeros s "candidate_vbmm_5"
  upstream : Zeros s "candidate_vmm_8"
  output : Zeros s "candidate_vbmm_3"

structure Outputs (seq : Sequence) (s : State Word) : Prop where
  query : WideHeads s (queryPort seq) Bool.true
  key : WideHeads s (keyPort seq) Bool.false
  value : WideZeros s (valuePort seq)
  upstream : WideZeros s (upstreamPort seq)
  output : WideZeros s (outputPort seq)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (known i hi)

private theorem first_part (M : Algebra Word) (seq : Sequence) (s t : State Word)
    (ran : Trace M ReuseCastSource.former
      (slice ReuseCastSource.donorBody (CandidateCastDonor.offset seq .query) 15)
      (relabel firstNames.symm s) t) :
    Trace M limits (slice targetBody (start seq) 15) s (relabel firstNames t) := by
  cases seq
  · exact ReuseCastSource.First.transport M s t ran
  · exact ReuseCastSource.Second.transport M s t ran

private theorem last_part (M : Algebra Word) (seq : Sequence) (s t : State Word)
    (ran : Trace M ReuseValueCastSource.former
      (slice ReuseValueCastSource.donorBody (CandidateGradientInputs.start seq) 10) (relabel lastNames.symm s) t) :
    Trace M limits (slice targetBody (start seq + 15) 10) s (relabel lastNames t) := by
  cases seq
  · exact ReuseValueCastSource.First.transport M s t ran
  · exact ReuseValueCastSource.Second.transport M s t ran

private theorem layout (seq : Sequence) :
    slice targetBody (start seq) 15 ++ slice targetBody (start seq + 15) 10 =
      slice targetBody (start seq) 25 := by cases seq <;> rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (data : Inputs s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (start seq) 25) s t ∧ Outputs seq t := by
  obtain ⟨old, cast, words⟩ := CandidateCastDonor.execute rest seq (relabel firstNames.symm s)
    ⟨source_memory (names := firstNames) (source := "candidate_vcat_5") (target := "candidate_vcat_6") (by decide +kernel) data.query,
      source_memory (names := firstNames) (source := "candidate_vcat_6") (target := "candidate_vcat_7") (by decide +kernel) data.key,
      source_memory (names := firstNames) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5") (by decide +kernel) data.value⟩
  let a := relabel firstNames old
  have first := first_part (backend rest) seq s old cast
  obtain ⟨final, castZeros, upstream, output⟩ := CandidateGradientInputs.execute rest seq (relabel lastNames.symm a)
    (source_memory (names := lastNames) (source := "candidate_vmm_8") (target := "candidate_vmm_8") (by decide +kernel)
      (keep first (by cases seq <;> decide +kernel) data.upstream))
    (source_memory (names := lastNames) (source := "candidate_vbmm_3") (target := "candidate_vbmm_3") (by decide +kernel)
      (keep first (by cases seq <;> decide +kernel) data.output))
  have last := last_part (backend rest) seq a final castZeros
  exact ⟨relabel lastNames final, pin (first.concat last) (layout seq),
    ⟨keep last (by cases seq <;> decide +kernel)
        (target_memory (names := firstNames) (source := CandidateCastDonor.port seq .query) (target := queryPort seq)
          (by cases seq <;> decide +kernel) words.query),
      keep last (by cases seq <;> decide +kernel)
        (target_memory (names := firstNames) (source := CandidateCastDonor.port seq .key) (target := keyPort seq)
          (by cases seq <;> decide +kernel) words.key),
      keep last (by cases seq <;> decide +kernel)
        (target_memory (names := firstNames) (source := CandidateCastDonor.port seq .value) (target := valuePort seq)
          (by cases seq <;> decide +kernel) words.value),
      target_memory (names := lastNames) (source := CandidateGradientInputs.target seq .upstream) (target := upstreamPort seq)
        (by cases seq <;> decide +kernel) upstream,
      target_memory (names := lastNames) (source := CandidateGradientInputs.target seq .values) (target := outputPort seq)
        (by cases seq <;> decide +kernel) output⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateCasts

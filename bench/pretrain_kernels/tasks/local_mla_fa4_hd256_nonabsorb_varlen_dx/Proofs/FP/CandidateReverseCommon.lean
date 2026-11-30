import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateActivation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverseCommon

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open local_mla_fa4_absorb_varlen_dx.CandidateWideScore (area)
open local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities (pPort)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

private abbrev size (seg : Segment) := 8 * width seg * 256
abbrev bounds := WitnessInput.bounds
abbrev body := Kernels.candidate.surfaceBody
abbrev chunk (begin count : Nat) := (body.drop begin).take count

def weights : Segment → RegionName
  | .first => "candidate_vto_copy_24"
  | .middle => "candidate_vto_copy_27"
  | .last => "candidate_vto_copy_30"

def query : Segment → RegionName
  | .first => "candidate_vto_copy_22"
  | .middle => "candidate_vto_copy_25"
  | .last => "candidate_vto_copy_28"

def key : Segment → RegionName
  | .first => "candidate_vto_copy_23"
  | .middle => "candidate_vto_copy_26"
  | .last => "candidate_vto_copy_29"

def Wide (s : State Word) (port : RegionName) (count : Nat) (isQuery : Bool) : Prop :=
  ∀ i, i < count → ∃ v : FP.Value .fp32, s.mem port i = fp v ∧
    if i % 256 = 0 then v = local_mla_fa4_absorb_varlen_dx.WideScoreWords.headWord isQuery else IsZero v

structure Data (seg : Segment) (s : State Word) : Prop where
  probability : MemoryAs s (pPort seg) (8 * area seg)
    (fun i => fp (local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Softmax.probabilityWord seg i))
  weight : MemoryAs s (weights seg) (8 * area seg)
    (fun i => bf (local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Narrow.narrowedWord seg i))
  wideQuery : Wide s (query seg) (size seg) Bool.true
  wideKey : Wide s (key seg) (size seg) Bool.false

abbrev Upstream (s : State Word) :=
  MemoryAs s "candidate_vmm_4" 262144 (fun _ => bf plus16)

abbrev Values (s : State Word) :=
  MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)

structure Inputs (s : State Word) : Prop where
  first : Data .first s
  middle : Data .middle s
  last : Data .last s
  upstream : Upstream s
  baseValues : Values s

theorem move_wide {n : Renaming} {s : State Word} {src dst : RegionName} {count : Nat} {q : Bool}
    (port : n.regions src = dst) (before : Wide s src count q) : Wide (relabel n s) dst count q := by
  intro i live
  obtain ⟨v, read, category⟩ := before i live
  have same := relabel_mem n s src i
  rw [port] at same
  exact ⟨v, same.trans read, category⟩

/-- The value, probability and key-gradient stages read the probability,
narrowed weights and wide query. The input-gradient stage reads the key separately. -/
structure ReverseOperands (seg : Segment) (s : State Word) : Prop where
  probability : MemoryAs s (pPort seg) (8 * area seg)
    (fun i => fp (local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Softmax.probabilityWord seg i))
  weights : MemoryAs s (local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities.wPort seg) (8 * area seg)
    (fun i => bf (local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Narrow.narrowedWord seg i))
  query : local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities.Wide s seg Bool.true

theorem to_donor {n : Renaming} {s : State Word} (seg : Segment) (data : Data seg s)
    (p : n.regions (pPort seg) = pPort seg)
    (w : n.regions (local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities.wPort seg) = weights seg)
    (q : n.symm.regions (query seg) = local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities.qPort seg) :
    ReverseOperands seg (relabel n.symm s) :=
  ⟨source_memory p data.probability, source_memory w data.weight, move_wide q data.wideQuery⟩

theorem keep_wide {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {count : Nat} {q : Bool} (trace : Trace M bounds code s t)
    (clean : code.all (avoids r) = Bool.true) (words : Wide s r count q) : Wide t r count q := by
  intro i live
  obtain ⟨v, before, category⟩ := words i live
  exact ⟨v, (preserved M r i code clean s t trace.ran).trans before, category⟩

theorem keep_phase {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {seg : Segment} (trace : Trace M bounds code s t)
    (p : code.all (avoids (pPort seg)) = Bool.true)
    (w : code.all (avoids (weights seg)) = Bool.true)
    (q : code.all (avoids (query seg)) = Bool.true)
    (k : code.all (avoids (key seg)) = Bool.true)
    (data : Data seg s) : Data seg t :=
  ⟨keep trace p data.probability, keep trace w data.weight,
    keep_wide trace q data.wideQuery, keep_wide trace k data.wideKey⟩

#axiomsClean to_donor
#axiomsClean keep_phase

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverseCommon

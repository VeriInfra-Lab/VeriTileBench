import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateActivation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseCommon

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment size)
open local_mla_fa4_absorb_varlen_dx.CandidateWideScore (area)
open local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities (pPort)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

private abbrev names := CandidateForwardSource.names
abbrev bounds := BufferBounds.bounds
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
    if i % 192 = 0 then v = local_mla_fa4_absorb_varlen_dx.WideScoreWords.headWord isQuery else IsZero v

structure Data (seg : Segment) (s : State Word) : Prop where
  probability : MemoryAs s (pPort seg) (8 * area seg)
    (fun i => fp (local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Softmax.probabilityWord seg i))
  weight : MemoryAs s (weights seg) (8 * area seg)
    (fun i => bf (local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Narrow.narrowedWord seg i))
  wideQuery : Wide s (query seg) (size seg) Bool.true
  wideKey : Wide s (key seg) (size seg) Bool.false

abbrev Upstream (s : State Word) :=
  MemoryAs s "candidate_vmm_4" 131072 (fun _ => bf plus16)

abbrev Values (s : State Word) :=
  MemoryAs s "candidate_vbmm_1" 131072 (fun _ => bf plus16)

structure Inputs (s : State Word) : Prop where
  first : Data .first s
  middle : Data .middle s
  last : Data .last s
  upstream : Upstream s
  baseValues : Values s

attribute [local irreducible] relabel in
private theorem actual_memory {n : Renaming} {s : State Word} {old new : RegionName} {len : Nat} {data : Nat → Cell Word}
    (port : n.regions old = new) (word : MemoryAs (relabel n.symm s) old len data) :
    MemoryAs s new len data := by
  have same := target_memory (names := n) port word
  rw [relabel_inverse n s] at same
  exact same

theorem move_wide {n : Renaming} {s : State Word} {src dst : RegionName} {count : Nat} {q : Bool}
    (port : n.regions src = dst) (before : Wide s src count q) : Wide (relabel n s) dst count q := by
  intro i live
  obtain ⟨v, read, category⟩ := before i live
  have same := relabel_mem n s src i
  rw [port] at same
  exact ⟨v, same.trans read, category⟩

attribute [local irreducible] relabel in
private theorem actual_wide {n : Renaming} {s : State Word} {old new : RegionName} {len : Nat} {q : Bool}
    (port : n.regions old = new) (word : Wide (relabel n.symm s) old len q) :
    Wide s new len q := by
  have same := move_wide port word
  rw [relabel_inverse n s] at same
  exact same

attribute [local irreducible] relabel CandidateForwardSource.names in
private theorem of_donor {s : State Word} (seg : Segment)
    (data : local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.Data seg (relabel names.symm s)) :
    Data seg s := by
  let p := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.pPort
  let w := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.wPort
  let q := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.qPort
  let k := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.kPort
  have sourceP : names.regions (p seg) = pPort seg := by cases seg <;> decide +kernel
  have sourceW : names.regions (w seg) = weights seg := by cases seg <;> decide +kernel
  have sourceQ : names.regions (q seg) = query seg := by cases seg <;> decide +kernel
  have sourceK : names.regions (k seg) = key seg := by cases seg <;> decide +kernel
  exact ⟨actual_memory sourceP data.probability, actual_memory sourceW data.weights,
    actual_wide sourceQ data.query, actual_wide sourceK data.key⟩

attribute [local irreducible] relabel CandidateForwardSource.names in
theorem of_forward {s : State Word}
    (data : local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.Active (relabel names.symm s)) : Inputs s :=
  ⟨of_donor .first data.first, of_donor .middle data.middle, of_donor .last data.last,
    actual_memory (n := names) (by decide +kernel) data.gradient,
    actual_memory (n := names) (by decide +kernel) data.baseValues⟩

theorem to_donor {n : Renaming} {s : State Word} (seg : Segment) (data : Data seg s)
    (p : n.regions (pPort seg) = pPort seg)
    (w : n.regions (local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.wPort seg) = weights seg)
    (q : n.symm.regions (query seg) = local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.qPort seg)
    (k : n.symm.regions (key seg) = local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.kPort seg) :
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities.Data seg (relabel n.symm s) :=
  ⟨source_memory p data.probability, source_memory w data.weight,
    move_wide q data.wideQuery, move_wide k data.wideKey⟩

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

#axiomsClean of_forward
#axiomsClean to_donor
#axiomsClean keep_phase

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseCommon

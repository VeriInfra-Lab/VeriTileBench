import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePacking
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateNumericFirstSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateNumericMiddleSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateNumericLastSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx
open CandidateScoreWiden (Segment width size Widened)
open CandidateScorePack (ScoreWords)
open CandidateWideScore (area)
open ScoreNormalization
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 35500
set_option maxHeartbeats 4200000

private abbrev caps := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev slice (b : List ComputeStmt) (offset count : Nat) := (b.drop offset).take count
private abbrev donor := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
private abbrev donorBounds := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds

def offset : Segment → Nat
  | .first => 338
  | .middle => 390
  | .last => 442

def pPort : Segment → RegionName
  | .first => "candidate_vsoftmax"
  | .middle => "candidate_vsoftmax_1"
  | .last => "candidate_vsoftmax_2"

def wPort : Segment → RegionName
  | .first => "candidate_vto_copy_25"
  | .middle => "candidate_vto_copy_28"
  | .last => "candidate_vto_copy_31"

def qPort : Segment → RegionName
  | .first => "candidate_vto_copy_23"
  | .middle => "candidate_vto_copy_26"
  | .last => "candidate_vto_copy_29"

def kPort : Segment → RegionName
  | .first => "candidate_vto_copy_24"
  | .middle => "candidate_vto_copy_27"
  | .last => "candidate_vto_copy_30"

private def names : Segment → Renaming
  | .first => CandidateNumericFirstSource.names
  | .middle => CandidateNumericMiddleSource.names
  | .last => CandidateNumericLastSource.names

abbrev chunk (seg : Segment) := slice body (offset seg) 52

def Wide (s : State Word) (seg : Segment) (query : Bool) : Prop :=
  ∀ i, i < size seg → ∃ v : FP.Value .fp32,
    s.mem (if query then qPort seg else kPort seg) i = fp v ∧
      if i % 192 = 0 then v = WideScoreWords.headWord query else IsZero v

structure Data (seg : Segment) (s : State Word) : Prop where
  probability : MemoryAs s (pPort seg) (8 * area seg) (fun i => fp (Softmax.probabilityWord seg i))
  weights : MemoryAs s (wPort seg) (8 * area seg) (fun i => bf (Narrow.narrowedWord seg i))
  query : Wide s seg Bool.true
  key : Wide s seg Bool.false

private theorem join_slices (seg : Segment) :
    CandidateSegmentLogits.WidenChunk seg ++
      (CandidateSegmentLogits.ScoreChunk seg ++ (Softmax.chunk seg ++ Narrow.chunk seg)) =
    slice donor (CandidateScoreWiden.offset seg) 52 := by cases seg <;> rfl

private theorem transport (M : Algebra Word) (seg : Segment) (s t : State Word)
    (ran : Trace M donorBounds (slice donor (CandidateScoreWiden.offset seg) 52)
      (relabel (names seg).symm s) t) :
    Trace M caps (chunk seg) s (relabel (names seg) t) := by
  cases seg with
  | first => exact CandidateNumericFirstSource.execute M s t ran
  | middle => exact CandidateNumericMiddleSource.execute M s t ran
  | last => exact CandidateNumericLastSource.execute M s t ran

private theorem move_wide {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {seg : Segment} {q : Bool} (ran : Trace M donorBounds code s t)
    (readonly : code.all (avoids (CandidateScoreWiden.dest seg q)) = Bool.true)
    (port : (names seg).regions (CandidateScoreWiden.dest seg q) = (if q then qPort seg else kPort seg))
    (data : Widened s seg q) : Wide (relabel (names seg) t) seg q := by
  intro i hi
  obtain ⟨w, read, lane⟩ := data i hi
  have atDest := relabel_mem (names seg) t (CandidateScoreWiden.dest seg q) i
  rw [port] at atDest
  exact ⟨w, atDest.trans ((preserved M _ i code readonly s t ran.ran).trans read), lane⟩

attribute [local irreducible] relabel local_mla_fa4_absorb_varlen_dx.Kernels.candidate Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (query : ScoreWords s "candidate_vcat_6" Bool.true)
    (key : ScoreWords s "candidate_vcat_7" Bool.false) :
    ∃ t, Trace (backend rest) caps (chunk seg) s t ∧ Data seg t := by
  let n := names seg
  let M := backend rest
  have qIn : n.symm.regions "candidate_vcat_6" = "candidate_vcat_7" := by cases seg <;> decide +kernel
  have kIn : n.symm.regions "candidate_vcat_7" = "candidate_vcat_8" := by cases seg <;> decide +kernel
  obtain ⟨a, widen, q, k⟩ := CandidateSegmentLogits.widen rest seg (relabel n.symm s)
    (CandidatePacking.moved_score qIn query) (CandidatePacking.moved_score kIn key)
  obtain ⟨b, score, logits⟩ := CandidateSegmentLogits.score rest seg a q k
  obtain ⟨c, softmax, probabilities⟩ := Softmax.execute rest seg b logits
  obtain ⟨d, narrow, weights⟩ := Narrow.execute rest seg c probabilities
  have later := score.concat (softmax.concat narrow)
  have checked := pin (widen.concat later) (join_slices seg)
  have prob : n.regions (Softmax.target seg) = pPort seg := by cases seg <;> decide +kernel
  have rounded : n.regions (Narrow.target seg) = wPort seg := by cases seg <;> decide +kernel
  have qOut : n.regions (CandidateScoreWiden.dest seg Bool.true) = qPort seg := by cases seg <;> decide +kernel
  have kOut : n.regions (CandidateScoreWiden.dest seg Bool.false) = kPort seg := by cases seg <;> decide +kernel
  exact ⟨relabel n d, transport M seg s d checked,
    ⟨target_memory (names := n) prob (keep narrow (by cases seg <;> decide +kernel) probabilities),
      target_memory (names := n) rounded weights,
      move_wide later (by cases seg <;> decide +kernel) qOut q,
      move_wide later (by cases seg <;> decide +kernel) kOut k⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateProbabilities

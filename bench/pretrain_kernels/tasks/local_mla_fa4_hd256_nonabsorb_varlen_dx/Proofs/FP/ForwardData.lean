import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.SegmentProbabilities
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ForwardData
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open SegmentProbabilities (Data chunk keepWide)
open CandidateScoreWiden (Segment dest)
open ScoreNormalization
open ReferenceProbabilities (machine)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 22000000
abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds
abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
abbrev part (offset count : Nat) := (body.drop offset).take count
abbrev segments := chunk .first ++ (chunk .middle ++ chunk .last)
structure Active (s : State Word) : Prop where
  first : Data .first s
  middle : Data .middle s
  last : Data .last s
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  output : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  normalized : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16)

private theorem retain {M : Algebra Word} {s t : State Word} {seg : Segment} {code : List ComputeStmt}
    (run : Trace M limits code s t) (old : Data seg s)
    (p : code.all (avoids (Softmax.target seg)) = Bool.true) (w : code.all (avoids (Narrow.target seg)) = Bool.true)
    (q : code.all (avoids (dest seg Bool.true)) = Bool.true) (k : code.all (avoids (dest seg Bool.false)) = Bool.true) :
    Data seg t := ⟨keep run p old.probability, keep run w old.weights, keepWide run q old.query, keepWide run k old.key⟩

theorem execute (rest : Algebra Word) (s : State Word) (prepared : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Prepared "candidate_" s)
    (cos : FiniteMemory s "candidate_vto_copy_14" 8192) (sin : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits (part 144 194 ++ segments) s t ∧ Active t := by
  let g := local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend.geometricInput rest
  obtain ⟨a, projected, data⟩ := ProjectedHeads.execute rest s prepared cos sin
  obtain ⟨b, first, x⟩ := SegmentProbabilities.execute g .first a data.query data.key
  obtain ⟨c, middle, y⟩ := SegmentProbabilities.execute g .middle b
    (PackedWords.keepWords first (by decide +kernel) data.query) (PackedWords.keepWords first (by decide +kernel) data.key)
  have before := first.concat middle
  obtain ⟨t, last, z⟩ := SegmentProbabilities.execute g .last c
    (PackedWords.keepWords before (by decide +kernel) data.query) (PackedWords.keepWords before (by decide +kernel) data.key)
  have work := first.concat (middle.concat last)
  exact ⟨t, projected.concat work,
    ⟨retain (middle.concat last) x (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      retain last y (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), z,
      keep work (by decide +kernel) data.values, keep work (by decide +kernel) data.output,
      keep work (by decide +kernel) data.normalized⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ForwardData

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateSecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SecondSinkAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate74OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate75OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate76OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate77OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest WideFirstHeadRows)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input bounds)
open RotaryExecution (one_write)
open KeyNormalization (retain_words)
open SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 23000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev primitive (rest : Algebra Word) : Algebra Word :=
  witnessRest (SinkPreparation.literalRest rest)

private theorem at_source {M : Algebra Word} {code source : List ComputeStmt} {s t : State Word}
    (ran : Trace M bounds code s t) (same : code = source) : Trace M bounds source s t :=
  same ▸ ran

private def Collected (rest : Algebra Word) (s : State Word) (rows : Nat)
    (source : List ComputeStmt) : Prop :=
  ∃ t, Trace (SinkPreparation.model rest) bounds source s t ∧
    MemoryAs t "candidate_vcat_6" 2048 (fun _ => bf plus16) ∧ Frames [("candidate_vcat_6",rows)] s t

attribute [local irreducible] runCandidate75 in
private theorem collect_heads_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 524288) (outFit : rows ≤ bounds "candidate_vcat_6") (enough : 2048 ≤ rows)
    (words : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf plus16))
    {source : List ComputeStmt} (binding : (widthCandidate75 rows).surfaceBody = source) :
    Collected rest s rows source := by
  unfold Collected
  let final := runCandidate75 (primitive rest) rows s
  have ran : Trace (SinkPreparation.model rest) bounds (widthCandidate75 rows).surfaceBody s final.val :=
    ⟨final.property, safeCandidate75 (primitive rest) rows s bounds (by decide +kernel) (by decide +kernel) fit outFit⟩
  have result := stageWordsCandidate75 (primitive rest) rows s enough words
  have frame := one_write (frameCandidate75 (primitive rest) rows s)
  exact ⟨final.val, at_source ran binding, result, frame⟩

attribute [local irreducible] Kernels.candidate in
private theorem collect_heads (rest : Algebra Word) (s : State Word)
    (words : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf plus16)) :
    Collected rest s 524288 ((Kernels.candidate.surfaceBody.drop 416).take 5) :=
  collect_heads_at rest s 524288 (Nat.le_refl _) (by decide +kernel) (by decide) words widthCandidate75_exact

private def Written (rest : Algebra Word) (s : State Word)
    (source : List ComputeStmt) : Prop :=
  ∃ t, Trace (SinkPreparation.model rest) bounds source s t ∧ t.mem "out" 0 = bf plus16

attribute [local irreducible] runCandidate77 in
private theorem write_out_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (outFit : rows ≤ bounds "out") (positive : 0 < rows)
    (word : s.mem "candidate_vmm_3" 0 = bf plus16)
    {source : List ComputeStmt} (binding : (widthCandidate77 rows).surfaceBody = source) :
    Written rest s source := by
  unfold Written
  let operation := projectionRest (primitive rest)
  let final := runCandidate77 operation rows s
  have ran : Trace (SinkPreparation.model rest) bounds (widthCandidate77 rows).surfaceBody s final.val :=
    ⟨final.property, safeCandidate77 operation rows s bounds (by decide +kernel) fit outFit⟩
  have result := stageWordsCandidate77 operation rows s positive word
  exact ⟨final.val, at_source ran binding, result⟩

attribute [local irreducible] Kernels.candidate in
private theorem write_out (rest : Algebra Word) (s : State Word)
    (word : s.mem "candidate_vmm_3" 0 = bf plus16) :
    Written rest s ((Kernels.candidate.surfaceBody.drop 429).take 4) :=
  write_out_at rest s 131072 (Nat.le_refl _) (by decide +kernel) (by decide) word widthCandidate77_exact

theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds Kernels.candidate.surfaceBody s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨scores,prefixTrace,view,values,first,logits⟩ := CandidateSecondScores.ready rest s input
  have sinks : MemoryAs scores "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16) :=
    view.sinkLogits
  obtain ⟨prob,softmax,weights,softmaxFrames⟩ := SinkAttention.Second.execute rest scores logits sinks
  have readyValues := retain_words softmaxFrames (by decide +kernel) values
  obtain ⟨product,ranProduct,productFrame,_⟩ := runOutputCandidate74 (primitive rest) bounds prob
    weights readyValues (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have firstProduct : WideFirstHeadRows product "candidate_vbmm_3" 8 (fun _ => bf plus16) := by
    intro g j
    have separate : ∀ q ∈ SinkAttention.Second.writes, ("candidate_vbmm_3" : RegionName) ≠ q.1 := by
      decide +kernel
    exact (productFrame "candidate_vbmm_3" _ (Or.inl (by decide))).trans
      ((softmaxFrames "candidate_vbmm_3" _ (fun q h => Or.inl (separate q h))).trans (first g j))
  obtain ⟨heads,collected,joined,joinFrame⟩ := collect_heads rest product firstProduct
  have frames := softmaxFrames.append ((one_write productFrame).append joinFrame)
  have readyProjection : MemoryAs heads "candidate_vto_copy_6" 1048576 (fun _ => bf plus16) :=
    retain_words frames (by decide +kernel) view.outputWeights
  obtain ⟨projection,ranProjection,_,projectionWord⟩ := runOutputCandidate76 (primitive rest) bounds
    heads joined readyProjection (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t,ranWrite,out⟩ := write_out rest projection projectionWord
  have blocks :
      Kernels.candidate.surfaceBody.take 386 ++
        (((Kernels.candidate.surfaceBody.drop 386).take 26) ++
          (((Kernels.candidate.surfaceBody.drop 412).take 4) ++
            (((Kernels.candidate.surfaceBody.drop 416).take 5) ++
              (((Kernels.candidate.surfaceBody.drop 421).take 8) ++
                ((Kernels.candidate.surfaceBody.drop 429).take 4))))) = Kernels.candidate.surfaceBody := rfl
  exact ⟨t,at_source (prefixTrace.concat (softmax.concat (ranProduct.concat
    (collected.concat (ranProjection.concat ranWrite))))) blocks,out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateOutput

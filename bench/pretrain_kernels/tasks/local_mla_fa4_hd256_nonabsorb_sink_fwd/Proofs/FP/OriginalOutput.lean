import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalSinkAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal60OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal61OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal62OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.OriginalOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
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

private def Written (rest : Algebra Word) (s : State Word)
    (source : List ComputeStmt) : Prop :=
  ∃ t, Trace (SinkPreparation.model rest) bounds source s t ∧ t.mem "out" 0 = bf nan16

attribute [local irreducible] runOriginal62 in
private theorem write_out_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (outFit : rows ≤ bounds "out") (positive : 0 < rows)
    (word : s.mem "vmm_4" 0 = bf nan16)
    {source : List ComputeStmt} (binding : (widthOriginal62 rows).surfaceBody = source) :
    Written rest s source := by
  unfold Written
  let operation := projectionRest (primitive rest)
  let final := runOriginal62 operation rows s
  have ran : Trace (SinkPreparation.model rest) bounds (widthOriginal62 rows).surfaceBody s final.val :=
    ⟨final.property, safeOriginal62 operation rows s bounds (by decide +kernel) fit outFit⟩
  have result := stageWordsOriginal62 operation rows s positive word
  exact ⟨final.val, at_source ran binding, result⟩

attribute [local irreducible] Kernels.original in
private theorem write_out (rest : Algebra Word) (s : State Word)
    (word : s.mem "vmm_4" 0 = bf nan16) :
    Written rest s ((Kernels.original.surfaceBody.drop 345).take 4) :=
  write_out_at rest s 131072 (Nat.le_refl _) (by decide +kernel) (by decide) word widthOriginal62_exact

theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds Kernels.original.surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨scores,prefixTrace,view,values,logits⟩ := OriginalScores.ready rest s input
  have sinks : MemoryAs scores "vto_copy_14" 8 (fun _ => bf negativeInf16) := view.sinkLogits
  obtain ⟨prob,softmax,weights,softmaxFrames⟩ := SinkAttention.Original.execute rest scores logits sinks
  have readyValues := retain_words softmaxFrames (by decide +kernel) values
  obtain ⟨product,ranProduct,productFrame,words⟩ := runOutputOriginal60 (primitive rest) bounds prob
    weights readyValues (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have firstFrames := softmaxFrames.append (one_write productFrame)
  have readyProjection : MemoryAs product "vto_copy_6" 1048576 (fun _ => bf plus16) :=
    retain_words firstFrames (by decide +kernel) view.outputWeights
  obtain ⟨projection,ranProjection,_,projectionWord⟩ := runOutputOriginal61 (primitive rest) bounds
    product words readyProjection (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t,ranWrite,out⟩ := write_out rest projection projectionWord
  have blocks :
      Kernels.original.surfaceBody.take 307 ++
        (((Kernels.original.surfaceBody.drop 307).take 26) ++
          (((Kernels.original.surfaceBody.drop 333).take 4) ++
            (((Kernels.original.surfaceBody.drop 337).take 8) ++
              ((Kernels.original.surfaceBody.drop 345).take 4)))) = Kernels.original.surfaceBody := rfl
  exact ⟨t,at_source (prefixTrace.concat (softmax.concat (ranProduct.concat
    (ranProjection.concat ranWrite)))) blocks,out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.OriginalOutput

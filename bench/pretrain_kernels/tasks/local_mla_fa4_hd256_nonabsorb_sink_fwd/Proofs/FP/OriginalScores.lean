import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ConcatenatedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal54ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal55ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal56ScoreWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.OriginalScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input Prepared bounds)
open RotaryExecution (one_write)
open RotatedHeads (prepared_after_writes)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 27500
set_option maxHeartbeats 22000000

private theorem at_source {M : Algebra Word} {caps : RegionName → Nat}
    {code source : List ComputeStmt} {s t : State Word}
    (verified : Trace M caps code s t) (exactName : code = source) : Trace M caps source s t :=
  exactName ▸ verified

attribute [local irreducible] runOriginal55 in
private theorem scale (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 262144)
    (input : MemoryAs s "vbmm" 262144 (fun _ => bf positiveInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (widthOriginal55 rows).surfaceBody s t ∧
      MemoryAs t "vmul_20" rows (fun _ => bf positiveInf16) ∧ Frames [("vmul_20",rows)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runOriginal55 primitive rows s
  have trace : Trace (SinkPreparation.model rest) bounds (widthOriginal55 rows).surfaceBody s next.val :=
    ⟨next.property, safeOriginal55 primitive rows s bounds
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have words : MemoryAs next.val "vmul_20" rows (fun _ => bf positiveInf16) :=
    stageWordsOriginal55 primitive rows s fit input
  have frame : Frames [("vmul_20",rows)] s next.val := one_write (frameOriginal55 primitive rows s)
  exact ⟨next.val,trace,words,frame⟩

attribute [local irreducible] runOriginal56 in
private theorem add_mask (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 262144)
    (input : MemoryAs s "vmul_20" 262144 (fun _ => bf positiveInf16))
    (validMask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (widthOriginal56 rows).surfaceBody s t ∧
      MemoryAs t "vadd_6" rows (fun _ => bf positiveInf16) ∧ Frames [("vadd_6",rows)] s t := by
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  let next := runOriginal56 primitive rows s
  have trace : Trace (SinkPreparation.model rest) bounds (widthOriginal56 rows).surfaceBody s next.val :=
    ⟨next.property, safeOriginal56 primitive rows s bounds
      (by decide +kernel) (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have words : MemoryAs next.val "vadd_6" rows (fun _ => bf positiveInf16) :=
    stageWordsOriginal56 primitive rows s fit input validMask
  have frame : Frames [("vadd_6",rows)] s next.val := one_write (frameOriginal56 primitive rows s)
  exact ⟨next.val,trace,words,frame⟩

theorem ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 307) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))) ∧
      MemoryAs t "vadd_6" 262144 (fun _ => bf positiveInf16) := by
  obtain ⟨heads,prefixTrace,view,mask,values,left,right⟩ := ConcatenatedHeads.original_ready rest s input
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨dot,dotTrace,dotFrame,scores⟩ := runScoreOriginal54 primitive bounds heads left right
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dotFrames : Frames [("vbmm",262144)] heads dot := one_write dotFrame
  obtain ⟨scaled,scaleTrace,scaledWords,scaleFrame⟩ :=
    scale rest dot 262144 (Nat.le_refl _) scores
  have oldMask := retain_words (dotFrames.append scaleFrame) (by decide) mask
  obtain ⟨t,addTrace,words,addFrame⟩ :=
    add_mask rest scaled 262144 (Nat.le_refl _) scaledWords oldMask
  have preserved := dotFrames.append (scaleFrame.append addFrame)
  have blocks : Kernels.original.surfaceBody.take 293 ++
      (((Kernels.original.surfaceBody.drop 293).take 4) ++
        (((Kernels.original.surfaceBody.drop 297).take 5) ++
          ((Kernels.original.surfaceBody.drop 302).take 5))) = Kernels.original.surfaceBody.take 307 := rfl
  refine ⟨t,?_,?_,?_,words⟩
  · exact at_source (prefixTrace.concat (dotTrace.concat
      ((at_source scaleTrace widthOriginal55_exact).concat (at_source addTrace widthOriginal56_exact)))) blocks
  · exact prepared_after_writes view preserved (by decide +kernel)
  · exact retain_words preserved (by decide) values

#axiomsClean ready
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.OriginalScores

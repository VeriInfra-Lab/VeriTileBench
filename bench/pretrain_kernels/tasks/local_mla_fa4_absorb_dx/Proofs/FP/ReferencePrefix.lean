import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferencePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp model witnessRest original_chunk5_with_tail_bounds
    original52 original53 original54 original55 original56 original57 original58 original59
    runOriginal59 safeOriginal59 frameOriginal59 widthOriginal59 widthOriginal59_exact)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferencePrefixSource (body former limits)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

abbrev backend (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

private theorem keep {writes : List (RegionName × Nat)} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (frame : Frames writes s t)
    (unused : r ∉ writes.map Prod.fst) (known : MemoryAs s r n word) :
    MemoryAs t r n word := by
  intro i live
  apply (frame r i ?_).trans (known i live)
  intro p hp
  exact Or.inl (fun same => unused (List.mem_map.mpr ⟨p, hp, same.symm⟩))

private theorem attention_source :
    original52.surfaceBody ++ original53.surfaceBody ++ original54.surfaceBody ++
    original55.surfaceBody ++ original56.surfaceBody ++ original57.surfaceBody ++ original58.surfaceBody =
      (body.drop 273).take 40 := rfl

private theorem cast_source : original59.surfaceBody = (body.drop 313).take 5 := rfl

attribute [local irreducible] runOriginal59 in
private theorem cast_preserves (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fits : rows ≤ 262144) (prob : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) former (widthOriginal59 rows).surfaceBody s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) ∧
      MemoryAs t "vto_copy_6" 524288 (fun _ => bf plus16) := by
  let primitive := witnessRest (withKeyWidth rest)
  let ran := runOriginal59 primitive rows s
  exact ⟨ran.val, ⟨ran.property, safeOriginal59 primitive rows s former
      (by decide +kernel) fits (fits.trans (by decide +kernel))⟩,
    fun i hi => (frameOriginal59 primitive rows s "vsoftmax" i (Or.inl (by decide))).trans (prob i hi),
    fun i hi => (frameOriginal59 primitive rows s "vto_copy_6" i (Or.inl (by decide))).trans (weight i hi)⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (Kernels.original.surfaceBody.take 318) s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) ∧
      MemoryAs t "vto_copy_6" 524288 (fun _ => bf plus16) := by
  obtain ⟨a, projection, heads⟩ := local_mla_fa4_absorb_fwd.OriginalProjection.execute rest s input
  obtain ⟨b, queryRun, query, queryFrame⟩ := local_mla_fa4_absorb_fwd.QueryRotary.original rest a heads.query
  obtain ⟨c, keyRun, key, keyFrame⟩ := local_mla_fa4_absorb_fwd.KeyRotary.original rest b
    (keep queryFrame (by decide) heads.latent)
  have frame := queryFrame.append keyFrame
  obtain ⟨d, attention, _, probability, outputWeight⟩ := original_chunk5_with_tail_bounds
    (withKeyWidth rest) former local_mla_fa4_absorb_fwd.WitnessInput.original_tail_fits c
    (keep keyFrame (by decide) query) key
    (keep frame (by decide) heads.mask) (keep frame (by decide) heads.query)
    (keep frame (by decide) heads.keyValue) (keep frame (by decide) heads.outputWeight)
  have first := concatenate_prefix (body := body) (offset := 203) (count := 35) projection queryRun
  have rotary := concatenate_prefix (body := body) (offset := 238) (count := 35) first keyRun
  have scored := concatenate_prefix (body := body) (offset := 273) (count := 40) rotary (pin attention attention_source)
  obtain ⟨t, narrowed, probAfter, weightAfter⟩ :=
    cast_preserves rest 262144 d (Nat.le_refl _) probability outputWeight
  have castRun := pin narrowed ((congrArg ComputeKernel.surfaceBody widthOriginal59_exact).trans cast_source)
  have executed := concatenate_prefix (body := body) (offset := 313) (count := 5) scored castRun
  exact ⟨t, ReferencePrefixSource.transfer (backend rest) s t executed, probAfter, weightAfter⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferencePrefix

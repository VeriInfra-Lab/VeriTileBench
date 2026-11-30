import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalTrigWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalAngleRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open OriginalTrigCode
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000

private abbrev source := Kernels.original.surfaceBody
private abbrev backend (rest : Algebra Word) := ProjectionRun.backend rest
private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

structure Values (s : State Word) : Prop where
  cos : MemoryAs s "vto_copy_17" 64 (fun _ => bf (FP.cast .bf16 .ieeeValue one32))
  sin : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)

private theorem source_partition :
    ((source.drop 114).take 5) ++ (((source.drop 119).take 5) ++
      (((source.drop 124).take 5) ++ (((source.drop 129).take 5) ++
        (((source.drop 134).take 5) ++ (((source.drop 139).take 5) ++
          ((source.drop 144).take 5)))))) = (source.drop 114).take 35 := rfl

private theorem exact_trace {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (trace : Trace M bounds a s t) (same : a = b) : Trace M bounds b s t := same ▸ trace

attribute [local irreducible] ConcatAngle.evaluate Cosine.evaluate CosineScale.evaluate
  Sine.evaluate SineScale.evaluate CosineCast.evaluate SineCast.evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (angle : ∀ i < 32, s.mem "vbmm" (i * 128) = fp zero32) :
    ∃ t, Trace (backend rest) bounds ((source.drop 114).take 35) s t ∧ Values t := by
  let M := primitive rest
  let a := (ConcatAngle.evaluate M 8192 s).val
  let b := (Cosine.evaluate M 8192 a).val
  let c := (CosineScale.evaluate M 8192 b).val
  let d := (Sine.evaluate M 8192 c).val
  let e := (SineScale.evaluate M 8192 d).val
  let f := (CosineCast.evaluate M 8192 e).val
  let t := (SineCast.evaluate M 8192 f).val
  have ra := exact_trace (ConcatAngle.trace M 8192 s bounds (by decide) (by decide +kernel)
    (by decide +kernel)) ConcatAngle.source
  have rb := exact_trace (Cosine.trace M 8192 a bounds (by decide) (by decide +kernel)
    (by decide +kernel)) Cosine.source
  have rc := exact_trace (CosineScale.trace M 8192 b bounds (by decide) (by decide +kernel)
    (by decide +kernel)) CosineScale.source
  have rd := exact_trace (Sine.trace M 8192 c bounds (by decide) (by decide +kernel)
    (by decide +kernel)) Sine.source
  have re := exact_trace (SineScale.trace M 8192 d bounds (by decide) (by decide +kernel)
    (by decide +kernel)) SineScale.source
  have rf := exact_trace (CosineCast.trace M 8192 e bounds (by decide) (by decide +kernel)
    (by decide +kernel)) CosineCast.source
  have rt := exact_trace (SineCast.trace M 8192 f bounds (by decide) (by decide +kernel)
    (by decide +kernel)) SineCast.source
  have concat := OriginalTrigWords.concat_zero rest 8192 s (by decide) angle
  have cos := OriginalTrigWords.cosine rest 8192 a (by decide) concat
  have scaleCos := OriginalTrigWords.cosine_scale rest 8192 b (by decide) cos
  have concatKeep : MemoryAs c "vcat" 64 (fun _ => fp zero32) := by
    intro i hi
    exact (CosineScale.frame M 8192 b "vcat" i (Or.inl (by decide))).trans
      ((Cosine.frame M 8192 a "vcat" i (Or.inl (by decide))).trans (concat i hi))
  have sin := OriginalTrigWords.sine rest 8192 c (by decide) concatKeep
  have scaleSin := OriginalTrigWords.sine_scale rest 8192 d (by decide) sin
  have cosKeep : MemoryAs e "vmul_9" 64 (fun _ => fp one32) := by
    intro i hi
    exact (SineScale.frame M 8192 d "vmul_9" i (Or.inl (by decide))).trans
      ((Sine.frame M 8192 c "vmul_9" i (Or.inl (by decide))).trans (scaleCos i hi))
  have cosWords := OriginalTrigWords.cosine_cast rest 8192 e (by decide) cosKeep
  have sinKeep : MemoryAs f "vmul_10" 64 (fun _ => fp zero32) := by
    intro i hi
    exact (CosineCast.frame M 8192 e "vmul_10" i (Or.inl (by decide))).trans (scaleSin i hi)
  have sinWords := OriginalTrigWords.sine_cast rest 8192 f (by decide) sinKeep
  refine ⟨t, exact_trace (ra.concat (rb.concat (rc.concat (rd.concat
    (re.concat (rf.concat rt)))))) source_partition, ⟨?_, sinWords⟩⟩
  intro i hi
  exact (SineCast.frame M 8192 f "vto_copy_17" i (Or.inl (by decide))).trans (cosWords i hi)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun

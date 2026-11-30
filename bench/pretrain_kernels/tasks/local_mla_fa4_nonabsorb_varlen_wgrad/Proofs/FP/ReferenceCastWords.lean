import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 22000000

private abbrev limits := local_mla_fa4_nonabsorb_varlen_fwd.BufferBounds.bounds
private abbrev source := local_mla_fa4_nonabsorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev chunk (offset count : Nat) := (source.drop offset).take count

abbrev rawKeys (s : State Word) :=
  MemoryAs s "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16))

structure KeyPending (s : State Word) : Prop where
  input : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyProjection : MemoryAs s "vto_copy_3" 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "vto_copy_4" 256 (fun _ => bf one16)
  keyHeads : rawKeys s
  output : MemoryAs s "vmul_6" 524288 (fun _ => fp zero32)

private theorem fits : ProjectionFits limits := by
  intro r n listed
  have checked : projectionPorts.all (fun pair => decide (pair.2 ≤ limits pair.1)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked _ listed)

private theorem first_layout :
    (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++
      original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody ++
      original8.surfaceBody ++ original9.surfaceBody) = chunk 0 50 := rfl

private theorem middle_layout :
    original10.surfaceBody ++ (original11.surfaceBody ++ (original12.surfaceBody ++
      original13.surfaceBody)) = chunk 50 20 := rfl

attribute [local irreducible] runOriginal10 runOriginal11 runOriginal12 runOriginal13 in
theorem prepare (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ a b, Trace (backend rest) limits (chunk 0 50) s a ∧
      Trace (backend rest) limits (chunk 50 20) a b ∧ KeyPending b := by
  let restage := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)
  let M := witnessRest restage
  obtain ⟨a, raw, tokens, qGain, kGain, qHeads, kWeight, kHead, output, qWeight, _⟩ :=
    original_projection_chunk0 restage limits fits s input.input input.queryProjection input.queryGain
      input.queryHeads input.keyProjection input.keyGain input.keyHeads input.outputWeight
  let p10 := runOriginal10 M 256 a
  have t10 : Trace (backend rest) limits (widthOriginal10 256).surfaceBody a p10.val :=
    ⟨p10.property, safeOriginal10 M 256 a limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  let p11 := runOriginal11 M 393216 p10.val
  have t11 : Trace (backend rest) limits (widthOriginal11 393216).surfaceBody p10.val p11.val :=
    ⟨p11.property, safeOriginal11 M 393216 p10.val limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  let p12 := runOriginal12 M 163840 p11.val
  have t12 : Trace (backend rest) limits (widthOriginal12 163840).surfaceBody p11.val p12.val :=
    ⟨p12.property, safeOriginal12 M 163840 p11.val limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  let p13 := runOriginal13 M 256 p12.val
  have t13 : Trace (backend rest) limits (widthOriginal13 256).surfaceBody p12.val p13.val :=
    ⟨p13.property, safeOriginal13 M 256 p12.val limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have qg := stageWordsOriginal10 M 256 a (by decide) qGain
  have qh := stageWordsOriginal11 M 393216 p10.val (by decide) (keep t10 (by decide +kernel) qHeads)
  have kw := stageWordsOriginal12 M 163840 p11.val (by decide)
    (keep (t10.concat t11) (by decide +kernel) kWeight)
  have kg := stageWordsOriginal13 M 256 p12.val (by decide)
    (keep (t10.concat (t11.concat t12)) (by decide +kernel) kGain)
  have casts := t10.concat (t11.concat (t12.concat t13))
  have code : (widthOriginal10 256).surfaceBody ++ ((widthOriginal11 393216).surfaceBody ++
      ((widthOriginal12 163840).surfaceBody ++ (widthOriginal13 256).surfaceBody)) = chunk 50 20 := by
    rw [widthOriginal10_exact, widthOriginal11_exact, widthOriginal12_exact, widthOriginal13_exact]
    exact middle_layout
  exact ⟨a, p13.val, pin raw first_layout, pin casts code,
    ⟨keep casts (by decide +kernel) tokens, keep casts (by decide +kernel) qWeight,
      keep (t11.concat (t12.concat t13)) (by decide +kernel) qg,
      keep (t12.concat t13) (by decide +kernel) qh, keep t13 (by decide +kernel) kw, kg,
      keep casts (by decide +kernel) kHead, keep casts (by decide +kernel) output⟩⟩

private theorem output_layout : original15.surfaceBody = chunk 75 5 := rfl
private theorem key_layout : original14.surfaceBody = chunk 70 5 := rfl

attribute [local irreducible] runOriginal15 in
theorem output_cast (rest : Algebra Word) (s : State Word)
    (output : MemoryAs s "vmul_6" 524288 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (chunk 75 5) s t ∧
      MemoryAs t "vto_copy_6" 524288 (fun _ => bf plus16) := by
  let M := witnessRest (local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest))
  let p := runOriginal15 M 524288 s
  exact ⟨p.val, pin ⟨p.property, safeOriginal15 M 524288 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩
    (congrArg ComputeKernel.surfaceBody widthOriginal15_exact |>.trans output_layout),
    stageWordsOriginal15 M 524288 s (by decide) output⟩

attribute [local irreducible] runOriginal14 in
theorem key_cast (rest : Algebra Word) (s : State Word) (key : rawKeys s) :
    ∃ t, Trace (backend rest) limits (chunk 70 5) s t ∧ MemoryAs t "vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16)) := by
  let M := witnessRest (local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest))
  let p := runOriginal14 M 524288 s
  exact ⟨p.val, pin ⟨p.property, safeOriginal14 M 524288 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩
    (congrArg ComputeKernel.surfaceBody widthOriginal14_exact |>.trans key_layout),
    stageWordsOriginal14 M 524288 s (by decide) key⟩

#axiomsClean prepare
#axiomsClean output_cast
#axiomsClean key_cast

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_fwd
open ProjectionPrefix (Inputs Projected)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 10200000

abbrev limits := local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
abbrev backend := local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model
abbrev originalBody := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody
abbrev candidateBody := local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private abbrev step (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count
private def region (side name : String) : RegionName := ⟨side ++ name⟩

structure Ready (side : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region side "vto_copy") 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryNorm : MemoryAs s (region side "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region side "vto_copy_2") 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s (region side "vto_copy_3") 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyNorm : MemoryAs s (region side "vto_copy_4") 256 (fun _ => bf one16)
  scaledKey : MemoryAs s (region side "vmul_5") 524288
    (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16))
  scaledOutput : MemoryAs s (region side "vmul_6") 524288 (fun _ => fp zero32)

theorem keep {M : Algebra Word} {b : RegionName → Nat} {program : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M b program s t)
    (frame : program.all (avoids r) = Bool.true) (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i program frame s t ran.ran).trans (data i hi)

private theorem recover {M : Algebra Word} {program : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M limits program s t)
    (frame : program.all (avoids r) = Bool.true) (data : MemoryAs t r n f) : MemoryAs s r n f :=
  fun i hi => (preserved M r i program frame s t ran.ran).symm.trans (data i hi)

private theorem fits : ProjectionFits limits := by
  have all := (by decide +kernel : projectionPorts.all (fun p => decide (p.2 ≤ limits p.1)) = Bool.true)
  intro n size present
  exact of_decide_eq_true (List.all_eq_true.mp all (n, size) present)

private theorem initial_layout (xs : List ComputeStmt) :
    xs.take 50 ++ step xs 50 20 ++ step xs 70 10 = xs.take 80 := by
  unfold step
  rw [← List.take_add, ← List.take_add]

private theorem prefix_layout (xs : List ComputeStmt) :
    xs.take 50 ++ step xs 50 20 = xs.take 70 := by
  unfold step
  rw [← List.take_add]

private theorem original_source :
    original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++
      original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody ++
      original8.surfaceBody ++ original9.surfaceBody = originalBody.take 50 := rfl

private theorem candidate_source :
    candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody ++
      candidate4.surfaceBody ++ candidate5.surfaceBody ++ candidate6.surfaceBody ++ candidate7.surfaceBody ++
      candidate8.surfaceBody ++ candidate9.surfaceBody = candidateBody.take 50 := rfl

attribute [local irreducible] Kernels.original in
theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (originalBody.take 70) s t ∧ Ready "" t := by
  obtain ⟨out, executed, projected, _⟩ := ProjectionPrefix.original_projection rest s input
  obtain ⟨t, first70, after70⟩ := split (pin executed (initial_layout originalBody).symm)
  obtain ⟨a, first50, next20⟩ := split first70
  obtain ⟨q, preludeRun, _, _, _, _, _, scaledKey, scaledOutput, _, _⟩ :=
    original_projection_chunk0 (projectionRest (literalRest rest)) limits fits s
      input.tokens input.queryProjection input.queryGamma input.queryHeads input.keyProjection
      input.keyGamma input.keyHeads input.outputWeights
  have checked : Trace (backend rest) limits (originalBody.take 50) s q :=
    pin preludeRun original_source
  have same : q = a := Option.some.inj (checked.ran.symm.trans first50.ran)
  exact ⟨t, pin first70 (prefix_layout originalBody),
    ⟨recover after70 (by decide +kernel) projected.tokens,
     recover after70 (by decide +kernel) projected.queryProjection,
     recover after70 (by decide +kernel) projected.queryGamma,
     recover after70 (by decide +kernel) projected.queryHeads,
     recover after70 (by decide +kernel) projected.keyProjection,
     recover after70 (by decide +kernel) projected.keyGamma,
     keep next20 (by decide +kernel) (same ▸ scaledKey),
     keep next20 (by decide +kernel) (same ▸ scaledOutput)⟩⟩

attribute [local irreducible] Kernels.candidate in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (candidateBody.take 70) s t ∧ Ready "candidate_" t := by
  obtain ⟨out, executed, projected, _⟩ := ProjectionPrefix.candidate_projection rest s input
  obtain ⟨t, first70, after70⟩ := split (pin executed (initial_layout candidateBody).symm)
  obtain ⟨a, first50, next20⟩ := split first70
  obtain ⟨q, preludeRun, _, _, _, _, scaledKey, scaledOutput, _, _, _⟩ :=
    candidate_projection_chunk0 (projectionRest (literalRest rest)) limits fits s
      input.tokens input.queryProjection input.queryGamma input.queryHeads input.keyProjection
      input.keyGamma input.keyHeads input.outputWeights
  have checked : Trace (backend rest) limits (candidateBody.take 50) s q :=
    pin preludeRun candidate_source
  have same : q = a := Option.some.inj (checked.ran.symm.trans first50.ran)
  exact ⟨t, pin first70 (prefix_layout candidateBody),
    ⟨recover after70 (by decide +kernel) projected.tokens,
     recover after70 (by decide +kernel) projected.queryProjection,
     recover after70 (by decide +kernel) projected.queryGamma,
     recover after70 (by decide +kernel) projected.queryHeads,
     recover after70 (by decide +kernel) projected.keyProjection,
     recover after70 (by decide +kernel) projected.keyGamma,
     keep next20 (by decide +kernel) (same ▸ scaledKey),
     keep next20 (by decide +kernel) (same ▸ scaledOutput)⟩⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary

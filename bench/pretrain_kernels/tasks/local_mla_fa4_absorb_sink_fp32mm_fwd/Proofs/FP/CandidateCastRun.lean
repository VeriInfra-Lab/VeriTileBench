import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.OutputStore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.CastReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf nan16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.WitnessInput.bounds
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

namespace CandidateExecution

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody

attribute [local irreducible] Casts.WidenKeys.evaluate in
theorem widen_keys (rest : Algebra Word) (s : State Word)
    (keys : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
      bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 515).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_34" 524288 (fun _ => fp zero32) := by
  let m := primitive rest
  let t := (Casts.WidenKeys.evaluate m 524288 s).val
  have r := EpilogueFrame.bind (Casts.WidenKeys.trace m 524288 s bounds
    (by decide) (by decide +kernel) (by decide +kernel)) Casts.WidenKeys.source
  exact ⟨t, r, CastReadback.widen_keys rest 524288 s (Nat.le_refl _) keys⟩

attribute [local irreducible] Casts.NarrowHeads.evaluate in
theorem narrow_heads (rest : Algebra Word) (s : State Word) (heads : HeadRun.FirstRows s) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 524).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_35" 1024 (fun _ => bf plus16) := by
  let m := primitive rest
  let t := (Casts.NarrowHeads.evaluate m 262144 s).val
  have r := EpilogueFrame.bind (Casts.NarrowHeads.trace m 262144 s bounds
    (by decide) (by decide +kernel) (by decide +kernel)) Casts.NarrowHeads.source
  exact ⟨t, r, CastReadback.narrow_heads rest 262144 s (by decide) heads⟩

private theorem store_source :
    (OutputStage83.code 131072).surfaceBody = source.drop 537 := rfl

theorem store_output (rest : Algebra Word) (s : State Word)
    (value : s.mem "candidate_vmm_7" 0 = bf plus16) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds (source.drop 537) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, ran, seen⟩ := OutputStore.execute (primitive rest) 131072 s bounds
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel) (by decide) value
  exact ⟨t, EpilogueFrame.bind ran store_source, seen⟩

#axiomsClean widen_keys
#axiomsClean narrow_heads
#axiomsClean store_output

end CandidateExecution

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd

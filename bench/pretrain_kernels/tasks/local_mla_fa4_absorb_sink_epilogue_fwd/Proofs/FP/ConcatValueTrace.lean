import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.AttentionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ConcatReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf memory_preserve)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback (ZeroProducts)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

attribute [local irreducible] OutputStage80.evaluate in
private theorem donor_concat (rest : Algebra Word) (rows : Nat) (s : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 1048576) (a : 524288 ≤ limits "candidate_vmm_4")
    (b : 524288 ≤ limits "candidate_vmm_6") (out : rows ≤ limits "candidate_vcat_2")
    (first : ZeroProducts s "candidate_vmm_4" 524288)
    (second : ZeroProducts s "candidate_vmm_6" 524288) :
    ∃ t, Trace (EpilogueWords.backend rest) limits (OutputStage80.code rows).surfaceBody s t ∧
      ZeroProducts t "candidate_vcat_2" rows := by
  let t := OutputStage80.evaluate (primitive rest) rows s
  have safe := OutputStage80.safe (primitive rest) rows s limits a b fit out
  exact ⟨t.val, ⟨t.property, safe⟩,
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ConcatReadback.words
      (primitive rest) rows s first second⟩

theorem concatenate_values (rest : Algebra Word) (s : State Word) (incoming : AttentionPrefix.PrefixData s) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 458).take 5) s t ∧
      ZeroProducts t "candidate_vcat_2" 1048576 := by
  let names := CandidateBindings.concatValuesNames
  let limits := sourceBounds names bounds
  let a := relabel names.symm s
  have first : ZeroProducts a "candidate_vmm_4" 524288 := by
    intro i inside
    change VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback.ZeroProduct (s.mem (names.regions "candidate_vmm_4") i)
    rw [show names.regions "candidate_vmm_4" = "candidate_vmm_4" by decide +kernel]
    exact incoming.first i inside
  have second : ZeroProducts a "candidate_vmm_6" 524288 := by
    intro i inside
    change VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback.ZeroProduct (s.mem (names.regions "candidate_vmm_6") i)
    rw [show names.regions "candidate_vmm_6" = "candidate_vmm_6" by decide +kernel]
    exact incoming.second i inside
  obtain ⟨t, ran, vals⟩ := donor_concat rest 1048576 a limits (Nat.le_refl _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) first second
  have sourceRun := Eq.mp (congrArg (fun code =>
    Trace (EpilogueWords.backend rest) limits code a t) OutputStage80.code_exact) ran
  refine ⟨relabel names t, CandidateBindings.concatValues.transfer_trace (EpilogueWords.backend rest) bounds
    s t sourceRun.ran sourceRun.safe, ?_⟩
  intro i inside
  rw [← show names.regions "candidate_vcat_2" = "candidate_vcat_2" by decide +kernel, relabel_mem]
  exact vals i inside

#axiomsClean concatenate_values

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNormalize

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage
  | subtract | exp

def offset : Sequence → Stage → Nat
  | .first, .subtract => 507
  | .first, .exp => 512
  | .second, .subtract => 616
  | .second, .exp => 621

def input : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vmasked_fill_6"
  | .first, .exp => "candidate_vsub_7"
  | .second, .subtract => "candidate_vmasked_fill_7"
  | .second, .exp => "candidate_vsub_11"

def output : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vsub_7"
  | .first, .exp => "candidate_vexp"
  | .second, .subtract => "candidate_vsub_11"
  | .second, .exp => "candidate_vexp_2"

private abbrev limits := WitnessInput.bounds

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let src := input seq stage
  let dst := output seq stage
  let normalizer : RegionName := "candidate_vcat_10"
  match seq, stage with
  | .first, .subtract => triton {
      r97_z = tl.arange($(rows))
      r97_value = (tl.load($(src) + ((((r97_z / $(16384)) % $(8)) * $(16384)) + (((r97_z / $(128)) % $(128)) * $(128)) + (r97_z % $(128))), dtype=tl.float32) - tl.load($(normalizer) + ((((r97_z / $(128)) % $(128)) * $(8)) + ((r97_z / $(16384)) % $(8))), dtype=tl.float32))
      r97_value = r97_value.to(tl.float32)
      r97_value = tl.broadcast_to(r97_value, [$(rows)])
      tl.store($(dst) + r97_z, r97_value)
    }
  | .first, .exp => triton {
      r98_z = tl.arange($(rows))
      r98_value = tl.exp(tl.load($(src) + ((((r98_z / $(16384)) % $(8)) * $(16384)) + (((r98_z / $(128)) % $(128)) * $(128)) + (r98_z % $(128))), dtype=tl.float32))
      r98_value = r98_value.to(tl.float32)
      r98_value = tl.broadcast_to(r98_value, [$(rows)])
      tl.store($(dst) + r98_z, r98_value)
    }
  | .second, .subtract => triton {
      r120_z = tl.arange($(rows))
      r120_value = (tl.load($(src) + ((((r120_z / $(16384)) % $(8)) * $(16384)) + (((r120_z / $(128)) % $(128)) * $(128)) + (r120_z % $(128))), dtype=tl.float32) - tl.load($(normalizer) + ((((r120_z / $(128)) % $(128)) * $(8)) + ((r120_z / $(16384)) % $(8)) + $(1024)), dtype=tl.float32))
      r120_value = r120_value.to(tl.float32)
      r120_value = tl.broadcast_to(r120_value, [$(rows)])
      tl.store($(dst) + r120_z, r120_value)
    }
  | .second, .exp => triton {
      r121_z = tl.arange($(rows))
      r121_value = tl.exp(tl.load($(src) + ((((r121_z / $(16384)) % $(8)) * $(16384)) + (((r121_z / $(128)) % $(128)) * $(128)) + (r121_z % $(128))), dtype=tl.float32))
      r121_value = r121_value.to(tl.float32)
      r121_value = tl.broadcast_to(r121_value, [$(rows)])
      tl.store($(dst) + r121_z, r121_value)
    }

def scoreAddress (i : Nat) : Nat := i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

theorem score_address (i : Nat) (live : i < 131072) : scoreAddress i = i := by unfold scoreAddress; omega

def normalizerAddress (seq : Sequence) (i : Nat) : Nat :=
  i / 128 % 128 * 8 + i / 16384 % 8 + (match seq with | .first => 0 | .second => 1024)

theorem normalizer_fit (seq : Sequence) (i : Nat) : normalizerAddress seq i < 2048 := by
  cases seq <;> simp only [normalizerAddress] <;> omega

theorem source (seq : Sequence) (stage : Stage) :
    (code 131072 seq stage).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5 := by
  cases seq <;> cases stage <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (seq : Sequence) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows seq stage).surfaceBody s = some t} := by
  cases seq <;> cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat]
     try rfl)

private theorem safe (rest : Algebra Word) (rows : Nat) (seq : Sequence) (stage : Stage) (s : State Word)
    (src : 131072 ≤ limits (input seq stage)) (dst : rows ≤ limits (output seq stage))
    (norm : 2048 ≤ limits "candidate_vcat_10") :
    Safety.traceSafeList (backend rest) limits (code rows seq stage).surfaceBody s := by
  have scoreFit (i : Nat) : scoreAddress i < 131072 := by unfold scoreAddress; omega
  cases seq <;> cases stage <;> simp only [input, output] at src dst
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    repeat' constructor
    all_goals
      intro i
      first
      | exact i.isLt.trans_le dst
      | exact (scoreFit i.val).trans_le src
      | exact (normalizer_fit .first i.val).trans_le norm
      | exact (normalizer_fit .second i.val).trans_le norm

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word) :
    Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5) s
      (evaluate rest 131072 seq stage s).val := by
  have trace : Trace (backend rest) limits (code 131072 seq stage).surfaceBody s
      (evaluate rest 131072 seq stage s).val :=
    ⟨(evaluate rest 131072 seq stage s).property,
      safe rest 131072 seq stage s (by cases seq <;> cases stage <;> decide +kernel)
        (by cases seq <;> cases stage <;> decide +kernel) (by decide +kernel)⟩
  exact pin trace (source seq stage)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNormalize

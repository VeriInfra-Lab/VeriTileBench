import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientNormalize

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage
  | subtract | exp

def offset : Sequence → Stage → Nat
  | .first, .subtract => 477
  | .first, .exp => 482
  | .second, .subtract => 600
  | .second, .exp => 605

def input : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vmasked_fill_6"
  | .first, .exp => "candidate_vsub_7"
  | .second, .subtract => "candidate_vmasked_fill_7"
  | .second, .exp => "candidate_vsub_10"

def output : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vsub_7"
  | .first, .exp => "candidate_vexp"
  | .second, .subtract => "candidate_vsub_10"
  | .second, .exp => "candidate_vexp_1"

private abbrev limits := WitnessBounds.bounds

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let src := input seq stage
  let dst := output seq stage
  let normalizer : RegionName := "candidate_vcat_6"
  match seq, stage with
  | .first, .subtract => triton {
      r91_z = tl.arange($(rows))
      r91_value = (tl.load($(src) + ((((r91_z / $(16384)) % $(8)) * $(16384)) + (((r91_z / $(128)) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.float32) - tl.load($(normalizer) + ((((r91_z / $(128)) % $(128)) * $(8)) + ((r91_z / $(16384)) % $(8))), dtype=tl.float32))
      r91_value = r91_value.to(tl.float32)
      r91_value = tl.broadcast_to(r91_value, [$(rows)])
      tl.store($(dst) + r91_z, r91_value)
    }
  | .first, .exp => triton {
      r92_z = tl.arange($(rows))
      r92_value = tl.exp(tl.load($(src) + ((((r92_z / $(16384)) % $(8)) * $(16384)) + (((r92_z / $(128)) % $(128)) * $(128)) + (r92_z % $(128))), dtype=tl.float32))
      r92_value = r92_value.to(tl.float32)
      r92_value = tl.broadcast_to(r92_value, [$(rows)])
      tl.store($(dst) + r92_z, r92_value)
    }
  | .second, .subtract => triton {
      r117_z = tl.arange($(rows))
      r117_value = (tl.load($(src) + ((((r117_z / $(16384)) % $(8)) * $(16384)) + (((r117_z / $(128)) % $(128)) * $(128)) + (r117_z % $(128))), dtype=tl.float32) - tl.load($(normalizer) + ((((r117_z / $(128)) % $(128)) * $(8)) + ((r117_z / $(16384)) % $(8)) + $(1024)), dtype=tl.float32))
      r117_value = r117_value.to(tl.float32)
      r117_value = tl.broadcast_to(r117_value, [$(rows)])
      tl.store($(dst) + r117_z, r117_value)
    }
  | .second, .exp => triton {
      r118_z = tl.arange($(rows))
      r118_value = tl.exp(tl.load($(src) + ((((r118_z / $(16384)) % $(8)) * $(16384)) + (((r118_z / $(128)) % $(128)) * $(128)) + (r118_z % $(128))), dtype=tl.float32))
      r118_value = r118_value.to(tl.float32)
      r118_value = tl.broadcast_to(r118_value, [$(rows)])
      tl.store($(dst) + r118_z, r118_value)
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
    (norm : 2048 ≤ limits "candidate_vcat_6") :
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientNormalize

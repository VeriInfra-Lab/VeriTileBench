import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalize

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientDerivative

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

open CandidateGradientNormalize (scoreAddress score_address)

inductive Stage
  | subtract | multiply

def offset : Sequence → Stage → Nat
  | .first, .subtract => 502
  | .first, .multiply => 507
  | .second, .subtract => 625
  | .second, .multiply => 630

def input : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vbmm_11"
  | .first, .multiply => "candidate_vexp"
  | .second, .subtract => "candidate_vbmm_16"
  | .second, .multiply => "candidate_vexp_1"

def rightInput : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vsum_1"
  | .first, .multiply => "candidate_vsub_8"
  | .second, .subtract => "candidate_vsum_2"
  | .second, .multiply => "candidate_vsub_11"

def output : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vsub_8"
  | .first, .multiply => "candidate_vmul_25"
  | .second, .subtract => "candidate_vsub_11"
  | .second, .multiply => "candidate_vmul_30"

private abbrev limits := WitnessBounds.bounds

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let lhs := input seq stage
  let rhs := rightInput seq stage
  let dst := output seq stage
  match seq, stage with
  | .first, .subtract => triton {
      r96_z = tl.arange($(rows))
      r96_value = (tl.load($(lhs) + ((((r96_z / $(16384)) % $(8)) * $(16384)) + (((r96_z / $(128)) % $(128)) * $(128)) + (r96_z % $(128))), dtype=tl.float32) - tl.load($(rhs) + ((((r96_z / $(16384)) % $(8)) * $(128)) + ((r96_z / $(128)) % $(128))), dtype=tl.float32))
      r96_value = r96_value.to(tl.float32)
      r96_value = tl.broadcast_to(r96_value, [$(rows)])
      tl.store($(dst) + r96_z, r96_value)
    }
  | .first, .multiply => triton {
      r97_z = tl.arange($(rows))
      r97_value = (tl.load($(lhs) + ((((r97_z / $(16384)) % $(8)) * $(16384)) + (((r97_z / $(128)) % $(128)) * $(128)) + (r97_z % $(128))), dtype=tl.float32) * tl.load($(rhs) + ((((r97_z / $(16384)) % $(8)) * $(16384)) + (((r97_z / $(128)) % $(128)) * $(128)) + (r97_z % $(128))), dtype=tl.float32))
      r97_value = r97_value.to(tl.float32)
      r97_value = tl.broadcast_to(r97_value, [$(rows)])
      tl.store($(dst) + r97_z, r97_value)
    }
  | .second, .subtract => triton {
      r122_z = tl.arange($(rows))
      r122_value = (tl.load($(lhs) + ((((r122_z / $(16384)) % $(8)) * $(16384)) + (((r122_z / $(128)) % $(128)) * $(128)) + (r122_z % $(128))), dtype=tl.float32) - tl.load($(rhs) + ((((r122_z / $(16384)) % $(8)) * $(128)) + ((r122_z / $(128)) % $(128))), dtype=tl.float32))
      r122_value = r122_value.to(tl.float32)
      r122_value = tl.broadcast_to(r122_value, [$(rows)])
      tl.store($(dst) + r122_z, r122_value)
    }
  | .second, .multiply => triton {
      r123_z = tl.arange($(rows))
      r123_value = (tl.load($(lhs) + ((((r123_z / $(16384)) % $(8)) * $(16384)) + (((r123_z / $(128)) % $(128)) * $(128)) + (r123_z % $(128))), dtype=tl.float32) * tl.load($(rhs) + ((((r123_z / $(16384)) % $(8)) * $(16384)) + (((r123_z / $(128)) % $(128)) * $(128)) + (r123_z % $(128))), dtype=tl.float32))
      r123_value = r123_value.to(tl.float32)
      r123_value = tl.broadcast_to(r123_value, [$(rows)])
      tl.store($(dst) + r123_z, r123_value)
    }

def rightSize : Stage → Nat
  | .subtract => 1024
  | .multiply => 131072

def rightAddress (stage : Stage) (i : Nat) : Nat :=
  match stage with
  | .subtract => i / 16384 % 8 * 128 + i / 128 % 128
  | .multiply => scoreAddress i

theorem right_fit (stage : Stage) (i : Nat) : rightAddress stage i < rightSize stage := by
  cases stage <;> simp only [rightAddress, rightSize, scoreAddress] <;> omega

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
    (rhs : rightSize stage ≤ limits (rightInput seq stage)) :
    Safety.traceSafeList (backend rest) limits (code rows seq stage).surfaceBody s := by
  have scoreFit (i : Nat) : scoreAddress i < 131072 := by unfold scoreAddress; omega
  cases seq <;> cases stage <;> simp only [input, output, rightInput, rightSize] at src dst rhs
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
      | exact (right_fit .subtract i.val).trans_le rhs
      | exact (right_fit .multiply i.val).trans_le rhs

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word) :
    Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5) s
      (evaluate rest 131072 seq stage s).val := by
  have trace : Trace (backend rest) limits (code 131072 seq stage).surfaceBody s
      (evaluate rest 131072 seq stage s).val :=
    ⟨(evaluate rest 131072 seq stage s).property,
      safe rest 131072 seq stage s (by cases seq <;> cases stage <;> decide +kernel)
        (by cases seq <;> cases stage <;> decide +kernel)
        (by cases seq <;> cases stage <;> decide +kernel)⟩
  exact pin trace (source seq stage)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientDerivative

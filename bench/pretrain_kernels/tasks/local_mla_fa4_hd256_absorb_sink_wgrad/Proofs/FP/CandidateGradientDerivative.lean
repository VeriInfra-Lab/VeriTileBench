import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientNormalize

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientDerivative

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

open CandidateGradientNormalize (scoreAddress score_address)

inductive Stage
  | subtract | multiply

def offset : Sequence → Stage → Nat
  | .first, .subtract => 532
  | .first, .multiply => 537
  | .second, .subtract => 641
  | .second, .multiply => 646

def input : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vbmm_11"
  | .first, .multiply => "candidate_vexp"
  | .second, .subtract => "candidate_vbmm_16"
  | .second, .multiply => "candidate_vexp_2"

def rightInput : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vsum_1"
  | .first, .multiply => "candidate_vsub_8"
  | .second, .subtract => "candidate_vsum_3"
  | .second, .multiply => "candidate_vsub_12"

def output : Sequence → Stage → RegionName
  | .first, .subtract => "candidate_vsub_8"
  | .first, .multiply => "candidate_vmul_26"
  | .second, .subtract => "candidate_vsub_12"
  | .second, .multiply => "candidate_vmul_32"

private abbrev limits := WitnessInput.bounds

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let lhs := input seq stage
  let rhs := rightInput seq stage
  let dst := output seq stage
  match seq, stage with
  | .first, .subtract => triton {
      r102_z = tl.arange($(rows))
      r102_value = (tl.load($(lhs) + ((((r102_z / $(16384)) % $(8)) * $(16384)) + (((r102_z / $(128)) % $(128)) * $(128)) + (r102_z % $(128))), dtype=tl.float32) - tl.load($(rhs) + ((((r102_z / $(16384)) % $(8)) * $(128)) + ((r102_z / $(128)) % $(128))), dtype=tl.float32))
      r102_value = r102_value.to(tl.float32)
      r102_value = tl.broadcast_to(r102_value, [$(rows)])
      tl.store($(dst) + r102_z, r102_value)
    }
  | .first, .multiply => triton {
      r103_z = tl.arange($(rows))
      r103_value = (tl.load($(lhs) + ((((r103_z / $(16384)) % $(8)) * $(16384)) + (((r103_z / $(128)) % $(128)) * $(128)) + (r103_z % $(128))), dtype=tl.float32) * tl.load($(rhs) + ((((r103_z / $(16384)) % $(8)) * $(16384)) + (((r103_z / $(128)) % $(128)) * $(128)) + (r103_z % $(128))), dtype=tl.float32))
      r103_value = r103_value.to(tl.float32)
      r103_value = tl.broadcast_to(r103_value, [$(rows)])
      tl.store($(dst) + r103_z, r103_value)
    }
  | .second, .subtract => triton {
      r125_z = tl.arange($(rows))
      r125_value = (tl.load($(lhs) + ((((r125_z / $(16384)) % $(8)) * $(16384)) + (((r125_z / $(128)) % $(128)) * $(128)) + (r125_z % $(128))), dtype=tl.float32) - tl.load($(rhs) + ((((r125_z / $(16384)) % $(8)) * $(128)) + ((r125_z / $(128)) % $(128))), dtype=tl.float32))
      r125_value = r125_value.to(tl.float32)
      r125_value = tl.broadcast_to(r125_value, [$(rows)])
      tl.store($(dst) + r125_z, r125_value)
    }
  | .second, .multiply => triton {
      r126_z = tl.arange($(rows))
      r126_value = (tl.load($(lhs) + ((((r126_z / $(16384)) % $(8)) * $(16384)) + (((r126_z / $(128)) % $(128)) * $(128)) + (r126_z % $(128))), dtype=tl.float32) * tl.load($(rhs) + ((((r126_z / $(16384)) % $(8)) * $(16384)) + (((r126_z / $(128)) % $(128)) * $(128)) + (r126_z % $(128))), dtype=tl.float32))
      r126_value = r126_value.to(tl.float32)
      r126_value = tl.broadcast_to(r126_value, [$(rows)])
      tl.store($(dst) + r126_z, r126_value)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientDerivative

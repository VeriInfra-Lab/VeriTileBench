import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNarrow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp inverse16 mapped_literals strict_zero)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | scale | key | value

def offset : Sequence → Stage → Nat
  | .first, .scale => 546
  | .first, .key => 551
  | .first, .value => 560
  | .second, .scale => 655
  | .second, .key => 660
  | .second, .value => 669

def input : Sequence → Stage → RegionName
  | .first, .scale => "candidate_vbmm_13"
  | .first, .key => "candidate_vmul_28"
  | .first, .value => "candidate_vbmm_14"
  | .second, .scale => "candidate_vbmm_18"
  | .second, .key => "candidate_vmul_34"
  | .second, .value => "candidate_vbmm_19"

def output : Sequence → Stage → RegionName
  | .first, .scale => "candidate_vmul_28"
  | .first, .key => "candidate_vto_copy_49"
  | .first, .value => "candidate_vto_copy_50"
  | .second, .scale => "candidate_vmul_34"
  | .second, .key => "candidate_vto_copy_58"
  | .second, .value => "candidate_vto_copy_59"

private abbrev limits := WitnessInput.bounds

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let src := input seq stage
  let dst := output seq stage
  match seq, stage with
  | .first, .scale => triton {
      r105_z = tl.arange($(rows))
      r105_value = (tl.load($(src) + ((((r105_z / $(32768)) % $(8)) * $(32768)) + (((r105_z / $(256)) % $(128)) * $(256)) + (r105_z % $(256))), dtype=tl.float32) * 0.0625)
      r105_value = r105_value.to(tl.float32)
      r105_value = tl.broadcast_to(r105_value, [$(rows)])
      tl.store($(dst) + r105_z, r105_value)
    }
  | .first, .key => triton {
      r106_z = tl.arange($(rows))
      r106_value = tl.load($(src) + ((((r106_z / $(256)) % $(8)) * $(32768)) + (((r106_z / $(2048)) % $(128)) * $(256)) + (r106_z % $(256))), dtype=tl.float32)
      r106_value = r106_value.to(tl.bfloat16)
      r106_value = tl.broadcast_to(r106_value, [$(rows)])
      tl.store($(dst) + r106_z, r106_value)
    }
  | .first, .value => triton {
      r108_z = tl.arange($(rows))
      r108_value = tl.load($(src) + ((((r108_z / $(256)) % $(8)) * $(32768)) + (((r108_z / $(2048)) % $(128)) * $(256)) + (r108_z % $(256))), dtype=tl.float32)
      r108_value = r108_value.to(tl.bfloat16)
      r108_value = tl.broadcast_to(r108_value, [$(rows)])
      tl.store($(dst) + r108_z, r108_value)
    }
  | .second, .scale => triton {
      r128_z = tl.arange($(rows))
      r128_value = (tl.load($(src) + ((((r128_z / $(32768)) % $(8)) * $(32768)) + (((r128_z / $(256)) % $(128)) * $(256)) + (r128_z % $(256))), dtype=tl.float32) * 0.0625)
      r128_value = r128_value.to(tl.float32)
      r128_value = tl.broadcast_to(r128_value, [$(rows)])
      tl.store($(dst) + r128_z, r128_value)
    }
  | .second, .key => triton {
      r129_z = tl.arange($(rows))
      r129_value = tl.load($(src) + ((((r129_z / $(256)) % $(8)) * $(32768)) + (((r129_z / $(2048)) % $(128)) * $(256)) + (r129_z % $(256))), dtype=tl.float32)
      r129_value = r129_value.to(tl.bfloat16)
      r129_value = tl.broadcast_to(r129_value, [$(rows)])
      tl.store($(dst) + r129_z, r129_value)
    }
  | .second, .value => triton {
      r131_z = tl.arange($(rows))
      r131_value = tl.load($(src) + ((((r131_z / $(256)) % $(8)) * $(32768)) + (((r131_z / $(2048)) % $(128)) * $(256)) + (r131_z % $(256))), dtype=tl.float32)
      r131_value = r131_value.to(tl.bfloat16)
      r131_value = tl.broadcast_to(r131_value, [$(rows)])
      tl.store($(dst) + r131_z, r131_value)
    }

private def inputAddress (stage : Stage) (i : Nat) : Nat :=
  match stage with
  | .scale => i / 32768 % 8 * 32768 + i / 256 % 128 * 256 + i % 256
  | .key | .value => i / 256 % 8 * 32768 + i / 2048 % 128 * 256 + i % 256

private theorem address_fit (stage : Stage) (i : Nat) : inputAddress stage i < 262144 := by
  cases stage <;> simp only [inputAddress] <;> omega

def result : Stage → Cell Word
  | .scale => fp zero32
  | .key | .value => bf plus16

theorem source (seq : Sequence) (stage : Stage) :
    (code 262144 seq stage).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5 := by
  cases seq <;> cases stage <;> rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (seq : Sequence) (stage : Stage) (s : State Word) :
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
    (src : 262144 ≤ limits (input seq stage)) (dst : rows ≤ limits (output seq stage)) :
    Safety.traceSafeList (backend rest) limits (code rows seq stage).surfaceBody s := by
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
      | exact Nat.lt_of_lt_of_le (by omega) src

private theorem word (rest : Algebra Word) (rows : Nat) (seq : Sequence) (stage : Stage) (s : State Word)
    (zero : MemoryAs s (input seq stage) 262144 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows seq stage s).val (output seq stage) rows (fun _ => result stage) := by
  intro i live
  have read := zero _ (address_fit stage i)
  have literal : (backend rest).literal (some .fp32) .real 0.0625 = store32 inverse16 :=
    (mapped_literals (withBf16Sums (primitive (withKeyWidth (withLog rest)))) (some .fp32)).2.2.2.1
  cases seq <;> cases stage <;> simp only [evaluate, input, output, result, inputAddress] at read ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simp only [Fin.val_mk, read, read_fp]
  case first.scale =>
    rw [literal]
    exact congrArg fp strict_zero.2.2.1
  case second.scale =>
    rw [literal]
    exact congrArg fp strict_zero.2.2.1
  all_goals exact congrArg bf (show FP.cast .bf16 .ieeeValue zero32 = plus16 by decide +kernel)

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word)
    (zero : MemoryAs s (input seq stage) 262144 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5) s t ∧
      MemoryAs t (output seq stage) 262144 (fun _ => result stage) := by
  let t := evaluate rest 262144 seq stage s
  have trace : Trace (backend rest) limits (code 262144 seq stage).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 seq stage s (by cases seq <;> cases stage <;> decide +kernel)
      (by cases seq <;> cases stage <;> decide +kernel)⟩
  exact ⟨t.val, pin trace (source seq stage), word rest 262144 seq stage s zero⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNarrow

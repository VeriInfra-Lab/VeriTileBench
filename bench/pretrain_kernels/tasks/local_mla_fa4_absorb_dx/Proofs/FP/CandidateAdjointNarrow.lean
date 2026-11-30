import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateAdjointNarrow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp scoreScale mapped_literals witnessRest)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices


inductive Stage where
  | queryScale | query | keyScale | key | value

def rows : Stage → Nat
  | .value => 131072
  | _ => 196608

def offset : Sequence → Stage → Nat
  | .first, .queryScale => 516
  | .first, .query => 521
  | .first, .keyScale => 530
  | .first, .key => 535
  | .first, .value => 544
  | .second, .queryScale => 639
  | .second, .query => 644
  | .second, .keyScale => 653
  | .second, .key => 658
  | .second, .value => 667

def input : Sequence → Stage → RegionName
  | .first, .queryScale => "candidate_vbmm_12"
  | .first, .query => "candidate_vmul_26"
  | .first, .keyScale => "candidate_vbmm_13"
  | .first, .key => "candidate_vmul_27"
  | .first, .value => "candidate_vbmm_14"
  | .second, .queryScale => "candidate_vbmm_17"
  | .second, .query => "candidate_vmul_31"
  | .second, .keyScale => "candidate_vbmm_18"
  | .second, .key => "candidate_vmul_32"
  | .second, .value => "candidate_vbmm_19"

def output : Sequence → Stage → RegionName
  | .first, .queryScale => "candidate_vmul_26"
  | .first, .query => "candidate_vto_copy_41"
  | .first, .keyScale => "candidate_vmul_27"
  | .first, .key => "candidate_vto_copy_42"
  | .first, .value => "candidate_vto_copy_43"
  | .second, .queryScale => "candidate_vmul_31"
  | .second, .query => "candidate_vto_copy_49"
  | .second, .keyScale => "candidate_vmul_32"
  | .second, .key => "candidate_vto_copy_50"
  | .second, .value => "candidate_vto_copy_51"

private abbrev limits := WitnessBounds.bounds

private def code (count : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let src := input seq stage
  let dst := output seq stage
  match seq, stage with
  | .first, .queryScale => triton {
      r99_z = tl.arange($(count))
      r99_value = (tl.load($(src) + ((((r99_z / $(24576)) % $(8)) * $(24576)) + (((r99_z / $(192)) % $(128)) * $(192)) + (r99_z % $(192))), dtype=tl.float32) * 0.07216878364870322)
      r99_value = r99_value.to(tl.float32)
      r99_value = tl.broadcast_to(r99_value, [$(count)])
      tl.store($(dst) + r99_z, r99_value)
    }
  | .first, .query => triton {
      r100_z = tl.arange($(count))
      r100_value = tl.load($(src) + ((((r100_z / $(192)) % $(8)) * $(24576)) + (((r100_z / $(1536)) % $(128)) * $(192)) + (r100_z % $(192))), dtype=tl.float32)
      r100_value = r100_value.to(tl.bfloat16)
      r100_value = tl.broadcast_to(r100_value, [$(count)])
      tl.store($(dst) + r100_z, r100_value)
    }
  | .first, .keyScale => triton {
      r102_z = tl.arange($(count))
      r102_value = (tl.load($(src) + ((((r102_z / $(24576)) % $(8)) * $(24576)) + (((r102_z / $(192)) % $(128)) * $(192)) + (r102_z % $(192))), dtype=tl.float32) * 0.07216878364870322)
      r102_value = r102_value.to(tl.float32)
      r102_value = tl.broadcast_to(r102_value, [$(count)])
      tl.store($(dst) + r102_z, r102_value)
    }
  | .first, .key => triton {
      r103_z = tl.arange($(count))
      r103_value = tl.load($(src) + ((((r103_z / $(192)) % $(8)) * $(24576)) + (((r103_z / $(1536)) % $(128)) * $(192)) + (r103_z % $(192))), dtype=tl.float32)
      r103_value = r103_value.to(tl.bfloat16)
      r103_value = tl.broadcast_to(r103_value, [$(count)])
      tl.store($(dst) + r103_z, r103_value)
    }
  | .first, .value => triton {
      r105_z = tl.arange($(count))
      r105_value = tl.load($(src) + ((((r105_z / $(128)) % $(8)) * $(16384)) + (((r105_z / $(1024)) % $(128)) * $(128)) + (r105_z % $(128))), dtype=tl.float32)
      r105_value = r105_value.to(tl.bfloat16)
      r105_value = tl.broadcast_to(r105_value, [$(count)])
      tl.store($(dst) + r105_z, r105_value)
    }
  | .second, .queryScale => triton {
      r125_z = tl.arange($(count))
      r125_value = (tl.load($(src) + ((((r125_z / $(24576)) % $(8)) * $(24576)) + (((r125_z / $(192)) % $(128)) * $(192)) + (r125_z % $(192))), dtype=tl.float32) * 0.07216878364870322)
      r125_value = r125_value.to(tl.float32)
      r125_value = tl.broadcast_to(r125_value, [$(count)])
      tl.store($(dst) + r125_z, r125_value)
    }
  | .second, .query => triton {
      r126_z = tl.arange($(count))
      r126_value = tl.load($(src) + ((((r126_z / $(192)) % $(8)) * $(24576)) + (((r126_z / $(1536)) % $(128)) * $(192)) + (r126_z % $(192))), dtype=tl.float32)
      r126_value = r126_value.to(tl.bfloat16)
      r126_value = tl.broadcast_to(r126_value, [$(count)])
      tl.store($(dst) + r126_z, r126_value)
    }
  | .second, .keyScale => triton {
      r128_z = tl.arange($(count))
      r128_value = (tl.load($(src) + ((((r128_z / $(24576)) % $(8)) * $(24576)) + (((r128_z / $(192)) % $(128)) * $(192)) + (r128_z % $(192))), dtype=tl.float32) * 0.07216878364870322)
      r128_value = r128_value.to(tl.float32)
      r128_value = tl.broadcast_to(r128_value, [$(count)])
      tl.store($(dst) + r128_z, r128_value)
    }
  | .second, .key => triton {
      r129_z = tl.arange($(count))
      r129_value = tl.load($(src) + ((((r129_z / $(192)) % $(8)) * $(24576)) + (((r129_z / $(1536)) % $(128)) * $(192)) + (r129_z % $(192))), dtype=tl.float32)
      r129_value = r129_value.to(tl.bfloat16)
      r129_value = tl.broadcast_to(r129_value, [$(count)])
      tl.store($(dst) + r129_z, r129_value)
    }
  | .second, .value => triton {
      r131_z = tl.arange($(count))
      r131_value = tl.load($(src) + ((((r131_z / $(128)) % $(8)) * $(16384)) + (((r131_z / $(1024)) % $(128)) * $(128)) + (r131_z % $(128))), dtype=tl.float32)
      r131_value = r131_value.to(tl.bfloat16)
      r131_value = tl.broadcast_to(r131_value, [$(count)])
      tl.store($(dst) + r131_z, r131_value)
    }

private def inputAddress (stage : Stage) (i : Nat) : Nat :=
  match stage with
  | .queryScale | .keyScale => i / 24576 % 8 * 24576 + i / 192 % 128 * 192 + i % 192
  | .query | .key => i / 192 % 8 * 24576 + i / 1536 % 128 * 192 + i % 192
  | .value => i / 128 % 8 * 16384 + i / 1024 % 128 * 128 + i % 128

private theorem address_fit (stage : Stage) (i : Nat) : inputAddress stage i < rows stage := by
  cases stage <;> simp only [inputAddress, rows] <;> omega

def result : Stage → Cell Word
  | .queryScale | .keyScale => fp zero32
  | _ => bf plus16

theorem source (seq : Sequence) (stage : Stage) :
    (code (rows stage) seq stage).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5 := by
  cases seq <;> cases stage <;> rfl

private def evaluate (rest : Algebra Word) (count : Nat) (seq : Sequence) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code count seq stage).surfaceBody s = some t} := by
  cases seq <;> cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat]
     try rfl)

private theorem safe (rest : Algebra Word) (count : Nat) (seq : Sequence) (stage : Stage) (s : State Word)
    (src : rows stage ≤ limits (input seq stage)) (dst : count ≤ limits (output seq stage)) :
    Safety.traceSafeList (backend rest) limits (code count seq stage).surfaceBody s := by
  cases seq <;> cases stage <;> simp only [input, output, rows] at src dst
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

private theorem word (rest : Algebra Word) (count : Nat) (seq : Sequence) (stage : Stage) (s : State Word)
    (zero : MemoryAs s (input seq stage) (rows stage) (fun _ => fp zero32)) :
    MemoryAs (evaluate rest count seq stage s).val (output seq stage) count (fun _ => result stage) := by
  intro i live
  have read := zero _ (address_fit stage i)
  have literal : (backend rest).literal (some .fp32) .real 0.07216878364870322 = store32 scoreScale :=
    (mapped_literals (witnessRest (withKeyWidth (CandidateScores.argument rest))) (some .fp32)).2.2.2.2.2.2.2.1
  cases seq <;> cases stage <;> simp only [evaluate, input, output, result, inputAddress] at read ⊢
  all_goals
    rw [dense_at count _ _ _ i live]
    simp only [Fin.val_mk, read, read_fp]
  all_goals
    first
    | rw [literal]
      exact congrArg fp (show FP.mul .ieeeValue zero32 scoreScale = zero32 by decide +kernel)
    | skip
  all_goals exact congrArg bf (show FP.cast .bf16 .ieeeValue zero32 = plus16 by decide +kernel)

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word)
    (zero : MemoryAs s (input seq stage) (rows stage) (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5) s t ∧
      MemoryAs t (output seq stage) (rows stage) (fun _ => result stage) := by
  let t := evaluate rest (rows stage) seq stage s
  have trace : Trace (backend rest) limits (code (rows stage) seq stage).surfaceBody s t.val :=
    ⟨t.property, safe rest (rows stage) seq stage s (by cases seq <;> cases stage <;> decide +kernel)
      (by cases seq <;> cases stage <;> decide +kernel)⟩
  exact ⟨t.val, pin trace (source seq stage), word rest (rows stage) seq stage s zero⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateAdjointNarrow

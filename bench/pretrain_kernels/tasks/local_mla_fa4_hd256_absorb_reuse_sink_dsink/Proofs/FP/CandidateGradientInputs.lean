import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradientInputs

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (Kernels.candidate.surfaceBody.drop offset).take count

inductive Input where
  | upstream | values

def target : Sequence → Input → RegionName
  | .first, .upstream => "candidate_vto_copy_38"
  | .first, .values => "candidate_vto_copy_39"
  | .second, .upstream => "candidate_vto_copy_47"
  | .second, .values => "candidate_vto_copy_48"

private def source : Input → RegionName
  | .upstream => "candidate_vmm_8"
  | .values => "candidate_vbmm_3"

def start : Sequence → Nat
  | .first => 500
  | .second => 552

private def offset (seq : Sequence) : Input → Nat
  | .upstream => start seq
  | .values => start seq + 5

private def code (rows : Nat) (seq : Sequence) (kind : Input) : ComputeKernel :=
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vto_copy_38_ptr : RegionName := "candidate_vto_copy_38"
  let candidate_vto_copy_39_ptr : RegionName := "candidate_vto_copy_39"
  let candidate_vto_copy_47_ptr : RegionName := "candidate_vto_copy_47"
  let candidate_vto_copy_48_ptr : RegionName := "candidate_vto_copy_48"
  match seq, kind with
  | .first, .upstream => triton {
      r92_z = tl.arange($(rows))
      r92_value = tl.load($(candidate_vmm_8_ptr) + ((((r92_z / $(256)) % $(128)) * $(2048)) + (((r92_z / $(32768)) % $(8)) * $(256)) + (r92_z % $(256))), dtype=tl.bfloat16)
      r92_value = r92_value.to(tl.float32)
      r92_value = tl.broadcast_to(r92_value, [$(rows)])
      tl.store($(candidate_vto_copy_38_ptr) + r92_z, r92_value)
    }
  | .first, .values => triton {
      r93_z = tl.arange($(rows))
      r93_value = tl.load($(candidate_vbmm_3_ptr) + ((((r93_z / $(32768)) % $(8)) * $(65536)) + (((r93_z / $(256)) % $(128)) * $(256)) + (r93_z % $(256))), dtype=tl.bfloat16)
      r93_value = r93_value.to(tl.float32)
      r93_value = tl.broadcast_to(r93_value, [$(rows)])
      tl.store($(candidate_vto_copy_39_ptr) + r93_z, r93_value)
    }
  | .second, .upstream => triton {
      r102_z = tl.arange($(rows))
      r102_value = tl.load($(candidate_vmm_8_ptr) + ((((r102_z / $(256)) % $(128)) * $(2048)) + (((r102_z / $(32768)) % $(8)) * $(256)) + (r102_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r102_value = r102_value.to(tl.float32)
      r102_value = tl.broadcast_to(r102_value, [$(rows)])
      tl.store($(candidate_vto_copy_47_ptr) + r102_z, r102_value)
    }
  | .second, .values => triton {
      r103_z = tl.arange($(rows))
      r103_value = tl.load($(candidate_vbmm_3_ptr) + ((((r103_z / $(32768)) % $(8)) * $(65536)) + (((r103_z / $(256)) % $(128)) * $(256)) + (r103_z % $(256)) + $(32768)), dtype=tl.bfloat16)
      r103_value = r103_value.to(tl.float32)
      r103_value = tl.broadcast_to(r103_value, [$(rows)])
      tl.store($(candidate_vto_copy_48_ptr) + r103_z, r103_value)
    }

private theorem code_exact (seq : Sequence) (kind : Input) :
    (code 262144 seq kind).surfaceBody = slice (offset seq kind) 5 := by
  cases seq <;> cases kind <;> rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (seq : Sequence) (kind : Input) (s : State Word) :
    {t : State Word // run (backend rest) (code rows seq kind).surfaceBody s = some t} := by
  cases seq <;> cases kind <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat]
     try rfl)

private theorem safe (rest : Algebra Word) (rows : Nat) (seq : Sequence) (kind : Input) (s : State Word)
    (read : 524288 ≤ limits (source kind)) (write : rows ≤ limits (target seq kind)) :
    Safety.traceSafeList (backend rest) limits (code rows seq kind).surfaceBody s := by
  cases seq <;> cases kind <;> simp only [source, target] at read write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
    repeat' constructor
    all_goals
      try intro i
      try have live := i.isLt
      first | exact live.trans_le write | exact Nat.lt_of_lt_of_le (by omega) read

private theorem cast_word (rest : Algebra Word) (s : State Word) (r : RegionName) (i : Nat)
    (inside : i < 524288) (known : MemoryAs s r 524288 (fun _ => bf plus16)) :
    Cell.mk .real ((backend rest).cast (some .fp32) .bf16 .real ((s.mem r i).read .bf16)) = fp zero32 := by
  rw [known i inside, read_bf]
  exact congrArg fp (show FP.cast .fp32 .ieeeValue plus16 = zero32 by decide +kernel)

private theorem words (rest : Algebra Word) (rows : Nat) (seq : Sequence) (kind : Input) (s : State Word)
    (input : MemoryAs s (source kind) 524288 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows seq kind s).val (target seq kind) rows (fun _ => fp zero32) := by
  intro i live
  cases seq <;> cases kind <;> simp only [evaluate, source, target] at input ⊢
  · rw [dense_at rows "candidate_vto_copy_38" _ _ i live]
    exact cast_word rest s _ _ (by omega) input
  · rw [dense_at rows "candidate_vto_copy_39" _ _ i live]
    exact cast_word rest s _ _ (by omega) input
  · rw [dense_at rows "candidate_vto_copy_47" _ _ i live]
    exact cast_word rest s _ _ (by omega) input
  · rw [dense_at rows "candidate_vto_copy_48" _ _ i live]
    exact cast_word rest s _ _ (by omega) input

private abbrev Zeros (seq : Sequence) (kind : Input) (s : State Word) :=
  MemoryAs s (target seq kind) 262144 (fun _ => fp zero32)

attribute [local irreducible] Kernels.candidate evaluate in
private theorem run_input (rest : Algebra Word) (seq : Sequence) (kind : Input) (s : State Word)
    (input : MemoryAs s (source kind) 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice (offset seq kind) 5) s t ∧ Zeros seq kind t := by
  let t := evaluate rest 262144 seq kind s
  have ran : Trace (backend rest) limits (code 262144 seq kind).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 seq kind s
      (by cases kind <;> decide +kernel) (by cases seq <;> cases kind <;> decide +kernel)⟩
  exact ⟨t.val, pin ran (code_exact seq kind), words rest 262144 seq kind s input⟩

private theorem layout (seq : Sequence) :
    slice (offset seq .upstream) 5 ++ slice (offset seq .values) 5 = slice (start seq) 10 := by
  cases seq <;> rfl

private theorem values_frame (seq : Sequence) :
    (slice (offset seq .upstream) 5).all (avoids "candidate_vbmm_3") = Bool.true := by
  cases seq <;> decide +kernel

private theorem upstream_frame (seq : Sequence) :
    (slice (offset seq .values) 5).all (avoids (target seq .upstream)) = Bool.true := by
  cases seq <;> decide +kernel

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (upstream : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16))
    (values : MemoryAs s "candidate_vbmm_3" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice (start seq) 10) s t ∧ Zeros seq .upstream t ∧ Zeros seq .values t := by
  obtain ⟨a, aRun, aWords⟩ := run_input rest seq .upstream s upstream
  have saved : MemoryAs a "candidate_vbmm_3" 524288 (fun _ => bf plus16) :=
    fun i live => (preserved (backend rest) "candidate_vbmm_3" i _ (values_frame seq) s a aRun.ran).trans
      (values i live)
  obtain ⟨t, tRun, tWords⟩ := run_input rest seq .values a saved
  have first : Zeros seq .upstream t := fun i live =>
    (preserved (backend rest) (target seq .upstream) i _ (upstream_frame seq) a t tRun.ran).trans (aWords i live)
  exact ⟨t, pin (aRun.concat tRun) (layout seq), first, tWords⟩

#axiomsClean code_exact
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradientInputs

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogShift
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateSinkProbability

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp read_bf canonical_fp32_load exact_exps)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Triton.FP.StaticRegionFrame (avoidsRegion run_preserves)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private inductive Stage where
  | widen | subtract | exp

private def blockStart : Sequence → Nat
  | .first => 477
  | .second => 529

private def offset : Stage → Nat
  | .widen => 0
  | .subtract => 5
  | .exp => 10

private def width : Stage → Nat
  | .widen => 8
  | _ => 1024

private def widened : Sequence → RegionName
  | .first => "candidate_vto_copy_51"
  | .second => "candidate_vto_copy_60"

private def difference : Sequence → RegionName
  | .first => "candidate_vsub_9"
  | .second => "candidate_vsub_13"

def probabilityRegion : Sequence → RegionName
  | .first => "candidate_vexp_1"
  | .second => "candidate_vexp_3"

private def written (seq : Sequence) : Stage → RegionName
  | .widen => widened seq
  | .subtract => difference seq
  | .exp => probabilityRegion seq

private def read (seq : Sequence) : Stage → RegionName
  | .widen => "candidate_vto_copy_18"
  | .subtract => widened seq
  | .exp => difference seq

private def readLength : Stage → Nat
  | .widen | .subtract => 8
  | .exp => 1024

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody

private def code (rows : Nat) (seq : Sequence) (stage : Stage) : ComputeKernel :=
  let candidate_vcat_10_ptr : RegionName := "candidate_vcat_10"
  let candidate_vexp_1_ptr : RegionName := "candidate_vexp_1"
  let candidate_vexp_3_ptr : RegionName := "candidate_vexp_3"
  let candidate_vsub_13_ptr : RegionName := "candidate_vsub_13"
  let candidate_vsub_9_ptr : RegionName := "candidate_vsub_9"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vto_copy_51_ptr : RegionName := "candidate_vto_copy_51"
  let candidate_vto_copy_60_ptr : RegionName := "candidate_vto_copy_60"
  match seq, stage with
  | .first, .widen => triton {
      r90_z = tl.arange($(rows))
      r90_value = tl.load($(candidate_vto_copy_18_ptr) + r90_z, dtype=tl.bfloat16)
      r90_value = r90_value.to(tl.float32)
      r90_value = tl.broadcast_to(r90_value, [$(rows)])
      tl.store($(candidate_vto_copy_51_ptr) + r90_z, r90_value)
    }
  | .first, .subtract => triton {
      r91_z = tl.arange($(rows))
      r91_value = (tl.load($(candidate_vto_copy_51_ptr) + ((r91_z / $(128)) % $(8)), dtype=tl.float32) - tl.load($(candidate_vcat_10_ptr) + (((r91_z % $(128)) * $(8)) + ((r91_z / $(128)) % $(8))), dtype=tl.float32))
      r91_value = r91_value.to(tl.float32)
      r91_value = tl.broadcast_to(r91_value, [$(rows)])
      tl.store($(candidate_vsub_9_ptr) + r91_z, r91_value)
    }
  | .first, .exp => triton {
      r92_z = tl.arange($(rows))
      r92_value = tl.exp(tl.load($(candidate_vsub_9_ptr) + ((((r92_z / $(128)) % $(8)) * $(128)) + (r92_z % $(128))), dtype=tl.float32))
      r92_value = r92_value.to(tl.float32)
      r92_value = tl.broadcast_to(r92_value, [$(rows)])
      tl.store($(candidate_vexp_1_ptr) + r92_z, r92_value)
    }
  | .second, .widen => triton {
      r100_z = tl.arange($(rows))
      r100_value = tl.load($(candidate_vto_copy_18_ptr) + r100_z, dtype=tl.bfloat16)
      r100_value = r100_value.to(tl.float32)
      r100_value = tl.broadcast_to(r100_value, [$(rows)])
      tl.store($(candidate_vto_copy_60_ptr) + r100_z, r100_value)
    }
  | .second, .subtract => triton {
      r101_z = tl.arange($(rows))
      r101_value = (tl.load($(candidate_vto_copy_60_ptr) + ((r101_z / $(128)) % $(8)), dtype=tl.float32) - tl.load($(candidate_vcat_10_ptr) + (((r101_z % $(128)) * $(8)) + ((r101_z / $(128)) % $(8)) + $(1024)), dtype=tl.float32))
      r101_value = r101_value.to(tl.float32)
      r101_value = tl.broadcast_to(r101_value, [$(rows)])
      tl.store($(candidate_vsub_13_ptr) + r101_z, r101_value)
    }
  | .second, .exp => triton {
      r102_z = tl.arange($(rows))
      r102_value = tl.exp(tl.load($(candidate_vsub_13_ptr) + ((((r102_z / $(128)) % $(8)) * $(128)) + (r102_z % $(128))), dtype=tl.float32))
      r102_value = r102_value.to(tl.float32)
      r102_value = tl.broadcast_to(r102_value, [$(rows)])
      tl.store($(candidate_vexp_3_ptr) + r102_z, r102_value)
    }

private theorem source (seq : Sequence) (stage : Stage) :
    (code (width stage) seq stage).surfaceBody = ((body.drop (blockStart seq + offset stage)).take 5) := by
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
    (fit : rows ≤ width stage) (input : readLength stage ≤ limits (read seq stage))
    (out : rows ≤ limits (written seq stage)) (lse : 2048 ≤ limits "candidate_vcat_10") :
    Safety.traceSafeList (backend rest) limits (code rows seq stage).surfaceBody s := by
  cases seq <;> cases stage <;>
    simp only [width, readLength, read, written, widened, difference, probabilityRegion] at fit input out
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
    repeat' constructor
    all_goals
      intro i
      have live := i.isLt
      first | exact live.trans_le out | exact Nat.lt_of_lt_of_le (by omega) input |
        exact Nat.lt_of_lt_of_le (by omega) lse

private theorem widen_word (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    MemoryAs (evaluate rest 8 seq .widen s).val (widened seq) 8 (fun _ => fp negativeInfinity) := by
  intro i live
  have widenedValue : FP.cast .fp32 .ieeeValue SinkLogits.negativeInf16 = negativeInfinity :=
    by decide +kernel
  cases seq <;> simp only [evaluate, widened]
  · rw [dense_at 8 "candidate_vto_copy_51" _ _ i live, sink i live, read_bf]
    exact congrArg fp widenedValue
  · rw [dense_at 8 "candidate_vto_copy_60" _ _ i live, sink i live, read_bf]
    exact congrArg fp widenedValue

private theorem subtraction (i : Nat) (out : i < 1024) (base : Nat) (baseValid : base = 0 ∨ base = 1024)
    (s : State Word) (port : RegionName)
    (sink : MemoryAs s port 8 (fun _ => fp negativeInfinity))
    (lse : MemoryAs s "candidate_vcat_10" 2048 (fun j => CandidateJoinedOutputs.lseCell (j / 8))) :
    FP.sub .ieeeValue ((s.mem port (i / 128 % 8)).read .real).f32
      ((s.mem "candidate_vcat_10" (i % 128 * 8 + i / 128 % 8 + base)).read .real).f32 =
      negativeInfinity := by
  have address : i % 128 * 8 + i / 128 % 8 + base < 2048 := by
    rcases baseValid with h | h <;> omega
  rw [sink _ (Nat.mod_lt _ (by decide)), lse _ address]
  simp only [CandidateJoinedOutputs.lseCell, read_fp]
  exact CandidateLogShift.sink_shift _

private theorem subtract_word (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (sink : MemoryAs s (widened seq) 8 (fun _ => fp negativeInfinity))
    (lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => CandidateJoinedOutputs.lseCell (i / 8))) :
    MemoryAs (evaluate rest 1024 seq .subtract s).val (difference seq) 1024 (fun _ => fp negativeInfinity) := by
  intro i live
  cases seq
  · simp only [evaluate, difference]
    rw [dense_at 1024 "candidate_vsub_9" _ _ i live]
    exact congrArg fp (subtraction i live 0 (Or.inl rfl) s "candidate_vto_copy_51" sink lse)
  · simp only [evaluate, difference]
    rw [dense_at 1024 "candidate_vsub_13" _ _ i live]
    exact congrArg fp (subtraction i live 1024 (Or.inr rfl) s "candidate_vto_copy_60" sink lse)

private theorem exp_word (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (delta : MemoryAs s (difference seq) 1024 (fun _ => fp negativeInfinity)) :
    MemoryAs (evaluate rest 1024 seq .exp s).val (probabilityRegion seq) 1024 (fun _ => fp zero32) := by
  let numericRest := projectionRest (literalRest (withBf16Sums (withKeyWidth (withLog rest))))
  intro i live
  have addr : i / 128 % 8 * 128 + i % 128 = i := by omega
  have result := (exact_exps numericRest (some ComputeDType.fp32)).2.1
  cases seq
  · simp only [difference] at delta
    simp only [evaluate, probabilityRegion]
    rw [dense_at 1024 "candidate_vexp_1" _ _ i live, addr, delta i live, read_fp]
    exact congrArg (Cell.mk .real) result
  · simp only [difference] at delta
    simp only [evaluate, probabilityRegion]
    rw [dense_at 1024 "candidate_vexp_3" _ _ i live, addr, delta i live, read_fp]
    exact congrArg (Cell.mk .real) result

#axiomsClean source
#axiomsClean safe
#axiomsClean widen_word
#axiomsClean subtract_word
#axiomsClean exp_word

private abbrev stageSource (seq : Sequence) (stage : Stage) :=
  (body.drop (blockStart seq + offset stage)).take 5

private theorem partition (seq : Sequence) :
    stageSource seq .widen ++ (stageSource seq .subtract ++ stageSource seq .exp) =
      (body.drop (blockStart seq)).take 15 := by
  cases seq <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
private theorem run_stage (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word) :
    Trace (backend rest) limits (stageSource seq stage) s (evaluate rest (width stage) seq stage s).val := by
  have exactRun : Trace (backend rest) limits (code (width stage) seq stage).surfaceBody s
      (evaluate rest (width stage) seq stage s).val :=
    ⟨(evaluate rest (width stage) seq stage s).property,
    safe rest (width stage) seq stage s (Nat.le_refl _)
      (by cases seq <;> cases stage <;> decide +kernel)
      (by cases seq <;> cases stage <;> decide +kernel) (by decide +kernel)⟩
  exact pin exactRun (source seq stage)

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16))
    (lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => CandidateJoinedOutputs.lseCell (i / 8))) :
    ∃ t, Trace (backend rest) limits ((body.drop (blockStart seq)).take 15) s t ∧
      MemoryAs t (probabilityRegion seq) 1024 (fun _ => fp zero32) := by
  let a := (evaluate rest 8 seq .widen s).val
  let b := (evaluate rest 1024 seq .subtract a).val
  let t := (evaluate rest 1024 seq .exp b).val
  have ranA : Trace (backend rest) limits (stageSource seq .widen) s a :=
    run_stage rest seq .widen s
  have ranB : Trace (backend rest) limits (stageSource seq .subtract) a b :=
    run_stage rest seq .subtract a
  have ranT : Trace (backend rest) limits (stageSource seq .exp) b t :=
    run_stage rest seq .exp b
  have kept : MemoryAs a "candidate_vcat_10" 2048 (fun i => CandidateJoinedOutputs.lseCell (i / 8)) :=
    fun i live => (run_preserves (backend rest) (by cases seq <;> decide +kernel) ranA.ran i).trans (lse i live)
  have widenedSink := widen_word rest seq s sink
  have shifted := subtract_word rest seq a widenedSink kept
  exact ⟨t, pin (ranA.concat (ranB.concat ranT)) (partition seq), exp_word rest seq b shifted⟩

#axiomsClean run_stage
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateSinkProbability

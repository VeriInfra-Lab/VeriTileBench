import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientCastPass
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateHeadCast

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody

def offset : Sequence → Nat
  | .first => 580
  | .second => 703

private def bias : Sequence → Nat
  | .first => 0
  | .second => 16384

private abbrev output (seq : Sequence) := CandidateGradientCastPass.port seq .output

private def code (rows : Nat) (seq : Sequence) : ComputeKernel :=
  let src : RegionName := "candidate_vbmm_3"
  let dst := output seq
  match seq with
  | .first => triton {
      r110_z = tl.arange($(rows))
      r110_value = tl.load($(src) + ((((r110_z / $(16384)) % $(8)) * $(32768)) + (((r110_z / $(128)) % $(128)) * $(128)) + (r110_z % $(128))), dtype=tl.bfloat16)
      r110_value = r110_value.to(tl.float32)
      r110_value = tl.broadcast_to(r110_value, [$(rows)])
      tl.store($(dst) + r110_z, r110_value)
    }
  | .second => triton {
      r136_z = tl.arange($(rows))
      r136_value = tl.load($(src) + ((((r136_z / $(16384)) % $(8)) * $(32768)) + (((r136_z / $(128)) % $(128)) * $(128)) + (r136_z % $(128)) + $(16384)), dtype=tl.bfloat16)
      r136_value = r136_value.to(tl.float32)
      r136_value = tl.broadcast_to(r136_value, [$(rows)])
      tl.store($(dst) + r136_z, r136_value)
    }

private theorem source (seq : Sequence) :
    (code 131072 seq).surfaceBody = (surface.drop (offset seq)).take 5 := by cases seq <;> rfl

private def address (seq : Sequence) (i : Nat) :=
  i / 16384 % 8 * 32768 + i / 128 % 128 * 128 + i % 128 + bias seq

private theorem address_fit (seq : Sequence) (i : Nat) : address seq i < 262144 := by
  cases seq <;> simp only [address, bias] <;> omega

private def evaluate (M : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word) :
    {t : State Word // run M (code rows seq).surfaceBody s = some t} := by
  cases seq <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat]
     try rfl)

private theorem safe (M : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (src : 262144 ≤ bounds "candidate_vbmm_3") (dst : rows ≤ bounds (output seq)) :
    Safety.traceSafeList M bounds (code rows seq).surfaceBody s := by
  cases seq
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
    constructor
    · intro i
      exact Nat.lt_of_lt_of_le (by omega) src
    · intro i
      exact i.isLt.trans_le dst

private theorem read_back (M : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word) :
    MemoryAs (evaluate M rows seq s).val (output seq) rows
      (fun i => CandidateGradientFirstCasts.widened M (s.mem "candidate_vbmm_3" (address seq i))) := by
  intro i live
  cases seq <;> simp only [evaluate]
  all_goals rw [dense_at rows _ _ _ i live]
  all_goals simp only [address, bias, CandidateGradientFirstCasts.widened, Fin.val_mk, Nat.add_zero]

private theorem widen_zero (rest : Algebra Word) :
    CandidateGradientFirstCasts.widened (backend rest) (bf plus16) = fp zero32 := by
  simp only [CandidateGradientFirstCasts.widened, read_bf]
  exact congrArg fp (show FP.cast .fp32 .ieeeValue plus16 = zero32 by decide +kernel)

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) bounds ((surface.drop (offset seq)).take 5) s t ∧
      CandidateGradientCastPass.WideZeros t seq .output := by
  let M := backend rest
  let result := evaluate M 131072 seq s
  have ran : Trace M bounds (code 131072 seq).surfaceBody s result.val :=
    ⟨result.property, safe M 131072 seq s (by decide +kernel) (by cases seq <;> decide +kernel)⟩
  have words : MemoryAs result.val (output seq) 131072 (fun _ => fp zero32) := by
    intro i live
    refine (read_back M 131072 seq s i live).trans ?_
    dsimp only
    rw [input _ (address_fit seq i)]
    exact widen_zero rest
  refine ⟨result.val, pin ran (source seq), ?_⟩
  cases seq <;> exact words

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateHeadCast

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueConcatenationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate75OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

private abbrev limits := BufferBounds.bounds

private theorem value_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (first : MemoryAs s "candidate_vbmm_3" 131072 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vbmm_5" 131072 (fun _ => bf plus16)) :
    MemoryAs (runCandidate75 rest rows s).val "candidate_vcat_4" rows (fun _ => bf plus16) := by
  intro i live
  simp only [runCandidate75]
  rw [dense_at rows "candidate_vcat_4" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  split_ifs
  · rw [first _ (by omega), read_bf]
    rfl
  · rw [second _ (by omega), read_bf]
    rfl

private theorem value_source :
    (widthCandidate75 262144).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody.drop 386).take 5 :=
  rfl

attribute [local irreducible] runCandidate75 relabel in
theorem values (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vbmm_7" 131072 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vbmm_9" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((SourceLayout.candidate.drop 446).take 5) s t ∧
      MemoryAs t "candidate_vcat_9" 262144 (fun _ => bf plus16) := by
  let names := CandidateValueConcatenationSource.names
  let initial := relabel names.symm s
  let t := runCandidate75 rest 262144 initial
  have ran : Trace (model rest) bounds (widthCandidate75 262144).surfaceBody initial t.val :=
    ⟨t.property, safeCandidate75 rest 262144 initial bounds
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have word := value_word rest 262144 initial
    (source_memory (names := names) (by decide +kernel) first)
    (source_memory (names := names) (by decide +kernel) second)
  exact ⟨relabel names t.val, CandidateValueConcatenationSource.transport (model rest) s t.val (pin ran value_source),
    target_memory (names := names) (by decide +kernel) word⟩

private def normalizerCode (rows : Nat) : ComputeKernel :=
  let candidate_vlogsumexp_2_ptr : RegionName := "candidate_vlogsumexp_2"
  let candidate_vlogsumexp_3_ptr : RegionName := "candidate_vlogsumexp_3"
  let candidate_vcat_10_ptr : RegionName := "candidate_vcat_10"
  triton {
    r85_z = tl.arange($(rows))
    r85_value = tl.where(((r85_z / $(8)) % $(256)) < $(128), tl.load($(candidate_vlogsumexp_2_ptr) + (((r85_z % $(8)) * $(128)) + ((((r85_z / $(8)) % $(256)) - $(0)) % $(128))), dtype=tl.float32), tl.load($(candidate_vlogsumexp_3_ptr) + (((r85_z % $(8)) * $(128)) + ((((r85_z / $(8)) % $(256)) - $(128)) % $(128))), dtype=tl.float32))
    r85_value = r85_value.to(tl.float32)
    r85_value = tl.broadcast_to(r85_value, [$(rows)])
    tl.store($(candidate_vcat_10_ptr) + r85_z, r85_value)
  }

private theorem normalizer_source :
    (normalizerCode 2048).surfaceBody = (SourceLayout.candidate.drop 451).take 5 := rfl

private def runNormalizer (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (normalizerCode rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [normalizerCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  rfl

private theorem normalizer_safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (left : 1024 ≤ limits "candidate_vlogsumexp_2") (right : 1024 ≤ limits "candidate_vlogsumexp_3")
    (out : rows ≤ limits "candidate_vcat_10") :
    Safety.traceSafeList (model rest) limits (normalizerCode rows).surfaceBody s := by
  simp [normalizerCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) left
    | exact Nat.lt_of_lt_of_le (by omega) right

def lseCell (i : Nat) : Cell Word :=
  fp (CandidateLogSumExp.logSumExp ⟨i % 128, Nat.mod_lt _ (by decide)⟩)

private theorem normalizer_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell)
    (right : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell) :
    MemoryAs (runNormalizer rest rows s).val "candidate_vcat_10" rows (fun i => lseCell (i / 8)) := by
  intro i live
  simp only [runNormalizer]
  rw [dense_at rows "candidate_vcat_10" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  have firstIndex : (i % 8 * 128 + i / 8 % 128) % 128 = i / 8 % 128 := by omega
  have secondIndex (second : ¬ i / 8 % 256 < 128) :
      (i % 8 * 128 + (i / 8 % 256 - 128) % 128) % 128 = i / 8 % 128 := by omega
  split_ifs with first
  · rw [left _ (by omega), lseCell, read_fp]
    simp only [lseCell, firstIndex] <;> rfl
  · rw [right _ (by omega), lseCell, read_fp]
    simp only [lseCell, secondIndex first] <;> rfl

attribute [local irreducible] runNormalizer in
theorem normalizers (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell)
    (right : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell) :
    ∃ t, Trace (model rest) limits ((SourceLayout.candidate.drop 451).take 5) s t ∧
      MemoryAs t "candidate_vcat_10" 2048 (fun i => lseCell (i / 8)) := by
  let t := runNormalizer rest 2048 s
  have ran : Trace (model rest) limits (normalizerCode 2048).surfaceBody s t.val :=
    ⟨t.property, normalizer_safe rest 2048 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran normalizer_source, normalizer_word rest 2048 s left right⟩

#axiomsClean values
#axiomsClean normalizers

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateFirstAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparsePrefixReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateAdjointNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowCandidateCast

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private def code (n : Nat) : ComputeKernel := triton {
  r105_z = tl.arange($(n))
  r105_value = tl.load($("candidate_vbmm_14") + ((((r105_z / $(128)) % $(8)) * $(16384)) + (((r105_z / $(1024)) % $(128)) * $(128)) + (r105_z % $(128))), dtype=tl.float32)
  r105_value = r105_value.to(tl.bfloat16)
  r105_value = tl.broadcast_to(r105_value, [$(n)])
  tl.store($("candidate_vto_copy_43") + r105_z, r105_value)
}

def address (i : Nat) := i / 128 % 8 * 16384 + i / 1024 % 128 * 128 + i % 128

def narrowed (i : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (SparseOverflowCandidateDot.valueWord (address i))

private theorem address_fit (i : Nat) : address i < 131072 := by unfold address; omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 544).take 5 := rfl

private def evaluate (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (n : Nat) (s : State Word)
    (src : 131072 ≤ BufferBounds.bounds "candidate_vbmm_14")
    (dst : n ≤ BufferBounds.bounds "candidate_vto_copy_43") :
    Safety.traceSafeList (backend rest) BufferBounds.bounds (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  constructor
  · intro i
    exact (address_fit i.val).trans_le src
  · intro i
    exact i.isLt.trans_le dst

private theorem readback (rest : Algebra Word) (n : Nat) (s : State Word)
    (values : MemoryAs s "candidate_vbmm_14" 131072 (fun i => fp (SparseOverflowCandidateDot.valueWord i))) :
    MemoryAs (evaluate rest n s).val "candidate_vto_copy_43" n (fun i => bf (narrowed i)) := by
  intro i live
  have read := values (address i) (address_fit i)
  simp only [evaluate]
  rw [dense_at n _ _ _ i live]
  simp only [Fin.val_mk, address] at read ⊢
  rw [read]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (values : MemoryAs s "candidate_vbmm_14" 131072 (fun i => fp (SparseOverflowCandidateDot.valueWord i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((Kernels.candidate.surfaceBody.drop 544).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_43" 131072 (fun i => bf (narrowed i)) := by
  let t := evaluate rest 131072 s
  have ran : Trace (backend rest) BufferBounds.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest _ s (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, readback rest _ s values⟩

open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

structure Ready (s : State Word) : Prop where
  saved : SparseCandidateAttentionExecution.Ready s
  query : MemoryAs s "candidate_vto_copy_41" 196608 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vto_copy_42" 196608 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vto_copy_43" 131072 (fun i => bf (narrowed i))

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (CandidatePair.targetBody.take 549) s t ∧ Ready t := by
  obtain ⟨p, front, q, k, values⟩ := SparseCandidateFirstAdjoint.candidate rest s input dy
  obtain ⟨t, cast, narrowedValues⟩ := execute rest p values
  have run := concatenate_prefix (body := CandidatePair.targetBody) (offset := 544) (count := 5) front cast
  obtain ⟨a, attention, saved⟩ := SparseCandidateAttentionExecution.candidate rest s input dy
  have carry := SparsePrefixReadback.carry (body := CandidatePair.targetBody) (start := 426) (count := 123) attention run
  refine ⟨t, run, ⟨⟨carry _ (by decide +kernel) saved.query, carry _ (by decide +kernel) saved.key,
    carry _ (by decide +kernel) saved.upstream, carry _ (by decide +kernel) saved.values,
    carry _ (by decide +kernel) saved.joinedValues, carry _ (by decide +kernel) saved.normalizers,
    carry _ (by decide +kernel) saved.latent⟩, ?_, ?_, narrowedValues⟩⟩
  · exact fun i hi => (preserved (backend rest) _ i _ (by decide +kernel) p t cast.ran).trans (q i hi)
  · exact fun i hi => (preserved (backend rest) _ i _ (by decide +kernel) p t cast.ran).trans (k i hi)

theorem first_output : narrowed 0 = VeriTile.Triton.FP.FA4MLA.positiveInf16 :=
  SparseOverflowWords.first_candidate

#axiomsClean candidate
#axiomsClean first_output
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowCandidateCast

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateValueDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateAdjointNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateValueCast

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
  r102_z = tl.arange($(n))
  r102_value = tl.load($("candidate_vbmm_14") + ((((r102_z / $(128)) % $(8)) * $(16384)) + (((r102_z / $(1024)) % $(128)) * $(128)) + (r102_z % $(128))), dtype=tl.float32)
  r102_value = r102_value.to(tl.bfloat16)
  r102_value = tl.broadcast_to(r102_value, [$(n)])
  tl.store($("candidate_vto_copy_44") + r102_z, r102_value)
}

def address (i : Nat) := i / 128 % 8 * 16384 + i / 1024 % 128 * 128 + i % 128

def narrowed (i : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (SparseCandidateValueDot.valueWord (address i))

private theorem address_fit (i : Nat) : address i < 131072 := by unfold address; omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 530).take 5 := rfl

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
    (dst : n ≤ BufferBounds.bounds "candidate_vto_copy_44") :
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
    (values : MemoryAs s "candidate_vbmm_14" 131072 (fun i => fp (SparseCandidateValueDot.valueWord i))) :
    MemoryAs (evaluate rest n s).val "candidate_vto_copy_44" n (fun i => bf (narrowed i)) := by
  intro i live
  have read := values (address i) (address_fit i)
  simp only [evaluate]
  rw [dense_at n _ _ _ i live]
  simp only [Fin.val_mk, address] at read ⊢
  rw [read]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (values : MemoryAs s "candidate_vbmm_14" 131072 (fun i => fp (SparseCandidateValueDot.valueWord i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((Kernels.candidate.surfaceBody.drop 530).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_44" 131072 (fun i => bf (narrowed i)) := by
  let t := evaluate rest 131072 s
  have ran : Trace (backend rest) BufferBounds.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest _ s (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, readback rest _ s values⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateValueCast

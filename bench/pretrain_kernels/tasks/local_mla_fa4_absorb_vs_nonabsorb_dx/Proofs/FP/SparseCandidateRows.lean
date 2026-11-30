import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientReduction

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateRows

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp canonical_fp32_load sum_fp32 sum_real)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private inductive Stage
  | mul | sum

private def code (rows : Nat) : Stage → ComputeKernel
  | .mul => triton {
      r93_z = tl.arange($(rows))
      r93_value = (tl.load($("candidate_vto_copy_39") + ((((r93_z / $(16384)) % $(8)) * $(16384)) + (((r93_z / $(128)) % $(128)) * $(128)) + (r93_z % $(128))), dtype=tl.float32) * tl.load($("candidate_vto_copy_40") + ((((r93_z / $(16384)) % $(8)) * $(16384)) + (((r93_z / $(128)) % $(128)) * $(128)) + (r93_z % $(128))), dtype=tl.float32))
      r93_value = r93_value.to(tl.float32)
      r93_value = tl.broadcast_to(r93_value, [$(rows)])
      tl.store($("candidate_vmul_24") + r93_z, r93_value)
    }
  | .sum => triton {
      r94_z = tl.arange($(rows))
      r94_lane = tl.arange($(128))
      r94_value = tl.sum(tl.load($("candidate_vmul_24") + ((((r94_z[:, None] / $(128)) % $(8)) * $(16384)) + ((r94_z[:, None] % $(128)) * $(128)) + r94_lane[None, :]), dtype=tl.float32), axis=1)
      r94_value = r94_value.to(tl.float32)
      r94_value = tl.broadcast_to(r94_value, [$(rows)])
      tl.store($("candidate_vsum_1") + r94_z, r94_value)
    }

private def output : Stage → RegionName
  | .mul => "candidate_vmul_24"
  | .sum => "candidate_vsum_1"

private theorem source :
    (code 131072 .mul).surfaceBody ++ (code 1024 .sum).surfaceBody =
      (Kernels.candidate.surfaceBody.drop 487).take 11 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real]
     try rfl)

private theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (left : 131072 ≤ BufferBounds.bounds (match stage with | .mul => "candidate_vto_copy_39" | .sum => "candidate_vmul_24"))
    (right : 131072 ≤ BufferBounds.bounds "candidate_vto_copy_40")
    (out : rows ≤ BufferBounds.bounds (output stage)) :
    Safety.traceSafeList (backend rest) BufferBounds.bounds (code rows stage).surfaceBody s := by
  cases stage <;> simp only [output] at left out
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    repeat' constructor
    all_goals
      try intro i
      try intro j
      try have live := i.isLt
      try have lane := j.isLt
      first | exact live.trans_le out | exact Nat.lt_of_lt_of_le (by omega) left |
        exact Nat.lt_of_lt_of_le (by omega) right

private theorem products (rest : Algebra Word) (rows : Nat) (s : State Word)
    (annihilates : ∀ i, i < 131072 → FP.mul .ieeeValue
        ((s.mem "candidate_vto_copy_39" i).read .real).f32 zero32 = zero32)
    (forward : MemoryAs s "candidate_vto_copy_40" 131072 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows .mul s).val "candidate_vmul_24" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_24" _ _ i live]
  let address := i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128
  have fit : address < 131072 := by dsimp [address]; omega
  change fp (FP.mul .ieeeValue ((s.mem "candidate_vto_copy_39" address).read .real).f32
    ((s.mem "candidate_vto_copy_40" address).read .real).f32) = fp zero32
  rw [forward _ fit, read_fp]
  exact congrArg fp (annihilates _ fit)

private def rowAddress (i j : Nat) := i / 128 % 8 * 16384 + i % 128 * 128 + j

private theorem row_sum (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : MemoryAs s "candidate_vmul_24" 131072 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows .sum s).val "candidate_vsum_1" rows (fun _ => fp zero32) := by
  intro i live
  have reduced :
      (List.finRange 128).foldl (fun a j =>
        FP.add .ieeeValue a ((s.mem "candidate_vmul_24" (rowAddress i j.val)).read .real).f32) zero32 =
      zero32 := by
    apply foldl_fixed
    intro j _
    have lane := j.isLt
    rw [input _ (by unfold rowAddress; omega), read_fp]
    decide +kernel
  have insertion (j : Fin 128) :
      reduceIndex (shape := [rows, 128]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  simp only [evaluate]
  rw [dense_at rows "candidate_vsum_1" _ _ i live]
  simpa only [insertion, rowAddress, canonical_fp32_load] using congrArg fp reduced

attribute [local irreducible] evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (annihilates : ∀ i, i < 131072 → FP.mul .ieeeValue
        ((s.mem "candidate_vto_copy_39" i).read .real).f32 zero32 = zero32)
    (forward : MemoryAs s "candidate_vto_copy_40" 131072 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((Kernels.candidate.surfaceBody.drop 487).take 11) s t ∧
      MemoryAs t "candidate_vsum_1" 1024 (fun _ => fp zero32) := by
  let a := evaluate rest 131072 .mul s
  let t := evaluate rest 1024 .sum a.val
  have product : Trace (backend rest) BufferBounds.bounds (code 131072 .mul).surfaceBody s a.val :=
    ⟨a.property, safe rest 131072 .mul s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have reduced : Trace (backend rest) BufferBounds.bounds (code 1024 .sum).surfaceBody a.val t.val :=
    ⟨t.property, safe rest 1024 .sum a.val (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin (product.concat reduced) source,
    row_sum rest 1024 a.val (products rest 131072 s annihilates forward)⟩

theorem from_gradient (rest : Algebra Word) (s : State Word) (ready : SparseCandidateProbabilities.Ready s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((Kernels.candidate.surfaceBody.drop 487).take 11) s t ∧
      MemoryAs t "candidate_vsum_1" 1024 (fun _ => fp zero32) := by
  apply execute rest s _ ready.joined
  intro i bound
  rw [ready.gradient i bound, read_fp]
  unfold SparseOverflowCandidateDot.wideUpstream SparseOverflowWords.projected
  split <;> decide +kernel

#axiomsClean execute
#axiomsClean from_gradient
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateRows

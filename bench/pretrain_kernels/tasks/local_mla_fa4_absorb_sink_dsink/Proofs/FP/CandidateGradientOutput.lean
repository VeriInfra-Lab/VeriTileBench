import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateGradientOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf fp read_bf read_fp canonical_fp32_load sum_fp32 sum_real)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev backend (rest : Algebra Word) := model rest

inductive Stage where
  | first
  | join
  | narrow
  | store

structure Layout where
  offset : Nat
  count : Nat
  left : RegionName
  right : RegionName
  output : RegionName

def layout : Stage → Layout
  | .first => ⟨560, 5, "candidate_vneg", "", "candidate_vadd_14"⟩
  | .join => ⟨565, 5, "candidate_vadd_14", "candidate_vneg_1", "candidate_vadd_15"⟩
  | .narrow => ⟨570, 5, "candidate_vadd_15", "", "candidate_vto_copy_61"⟩
  | .store => ⟨575, 4, "candidate_vto_copy_61", "", "out"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vto_copy_61_ptr : RegionName := "candidate_vto_copy_61"
  let out_ptr : RegionName := "out"
  match stage with
  | .first => triton {
      r106_z = tl.arange($(rows))
      r106_value = (tl.load($(candidate_vneg_ptr) + r106_z, dtype=tl.float32) + 0.0)
      r106_value = r106_value.to(tl.float32)
      r106_value = tl.broadcast_to(r106_value, [$(rows)])
      tl.store($(candidate_vadd_14_ptr) + r106_z, r106_value)
    }
  | .join => triton {
      r107_z = tl.arange($(rows))
      r107_value = (tl.load($(candidate_vadd_14_ptr) + r107_z, dtype=tl.float32) + tl.load($(candidate_vneg_1_ptr) + r107_z, dtype=tl.float32))
      r107_value = r107_value.to(tl.float32)
      r107_value = tl.broadcast_to(r107_value, [$(rows)])
      tl.store($(candidate_vadd_15_ptr) + r107_z, r107_value)
    }
  | .narrow => triton {
      r108_z = tl.arange($(rows))
      r108_value = tl.load($(candidate_vadd_15_ptr) + r108_z, dtype=tl.float32)
      r108_value = r108_value.to(tl.bfloat16)
      r108_value = tl.broadcast_to(r108_value, [$(rows)])
      tl.store($(candidate_vto_copy_61_ptr) + r108_z, r108_value)
    }
  | .store => triton {
      z = tl.arange($(rows))
      value = tl.load($(candidate_vto_copy_61_ptr) + z, dtype=tl.bfloat16)
      value = tl.broadcast_to(value, [$(rows)])
      tl.store($(out_ptr) + z, value)
    }

theorem source (stage : Stage) :
    (code 8 stage).surfaceBody =
      ((SourceLayout.candidate.drop (layout stage).offset).take (layout stage).count) := by
  cases stage <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
       sum_fp32, sum_real]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (left : rows ≤ limits (layout stage).left)
    (right : stage = .join → rows ≤ limits (layout stage).right)
    (write : rows ≤ limits (layout stage).output) :
    Safety.traceSafeList (backend rest) limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [layout] at left right write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      sum_fp32, sum_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
  all_goals repeat' constructor
  all_goals intro i
  all_goals first
    | exact i.isLt.trans_le left
    | exact i.isLt.trans_le (right (by trivial))
    | exact i.isLt.trans_le write

#axiomsClean safe

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (stage : Stage) (s : State Word) :
    Trace (backend rest) BufferBounds.bounds
      ((SourceLayout.candidate.drop (layout stage).offset).take (layout stage).count) s
      (evaluate rest 8 stage s).val := by
  rw [← source stage]
  exact ⟨(evaluate ..).property,
    safe rest 8 stage s BufferBounds.bounds
      (by cases stage <;> decide +kernel) (by intro h; subst stage; decide +kernel)
      (by cases stage <;> decide +kernel)⟩

private theorem first_word (M : Algebra Word) (s : State Word) (x : FP.Value .fp32)
    (known : s.mem "candidate_vneg" 0 = fp x) :
    (evaluate M 8 .first s).val.mem "candidate_vadd_14" 0 = fp (FP.add .ieeeValue x zero32) := by
  simp only [evaluate]
  rw [dense_at 8 "candidate_vadd_14" _ _ 0 (by decide), known, read_fp,
    (VeriTile.Triton.FP.NonAbsorbWideScore.mapped_literals M (some .fp32)).2.2.2.2.2.2.2.2.2]
  rfl

private theorem join_word (M : Algebra Word) (s : State Word) (x y : FP.Value .fp32)
    (left : s.mem "candidate_vadd_14" 0 = fp x) (right : s.mem "candidate_vneg_1" 0 = fp y) :
    (evaluate M 8 .join s).val.mem "candidate_vadd_15" 0 = fp (FP.add .ieeeValue x y) := by
  simp only [evaluate]
  rw [dense_at 8 "candidate_vadd_15" _ _ 0 (by decide), left, right, read_fp, read_fp] <;> rfl

private theorem narrow_word (M : Algebra Word) (s : State Word) (x : FP.Value .fp32)
    (known : s.mem "candidate_vadd_15" 0 = fp x) :
    (evaluate M 8 .narrow s).val.mem "candidate_vto_copy_61" 0 = bf (FP.cast .bf16 .ieeeValue x) := by
  simp only [evaluate]
  rw [dense_at 8 "candidate_vto_copy_61" _ _ 0 (by decide), known, read_fp] <;> rfl

private theorem store_word (M : Algebra Word) (s : State Word) (x : FP.Value .bf16)
    (known : s.mem "candidate_vto_copy_61" 0 = bf x) :
    (evaluate M 8 .store s).val.mem "out" 0 = bf x := by
  simp only [evaluate]
  rw [dense_at 8 "out" _ _ 0 (by decide), known, read_bf] <;> rfl

private theorem preserve_second (M : Algebra Word) (s : State Word) :
    (evaluate M 8 .first s).val.mem "candidate_vneg_1" 0 = s.mem "candidate_vneg_1" 0 := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame 8 "candidate_vadd_14" _ _ "candidate_vneg_1" 0
    (Or.inl (by decide))

private theorem partition :
    ((SourceLayout.candidate.drop 560).take 5) ++ (((SourceLayout.candidate.drop 565).take 5) ++
      (((SourceLayout.candidate.drop 570).take 5) ++ ((SourceLayout.candidate.drop 575).take 4))) =
      SourceLayout.candidate.drop 560 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem observed (M : Algebra Word) (s : State Word) (x y : FP.Value .fp32)
    (first : s.mem "candidate_vneg" 0 = fp x) (second : s.mem "candidate_vneg_1" 0 = fp y) :
    ∃ t, Trace (backend M) BufferBounds.bounds (SourceLayout.candidate.drop 560) s t ∧
      t.mem "out" 0 = bf (FP.cast .bf16 .ieeeValue (FP.add .ieeeValue (FP.add .ieeeValue x zero32) y)) := by
  let a := (evaluate M 8 .first s).val
  let b := (evaluate M 8 .join a).val
  let c := (evaluate M 8 .narrow b).val
  let t := (evaluate M 8 .store c).val
  have merged := (execute M .first s).concat
    ((execute M .join a).concat ((execute M .narrow b).concat (execute M .store c)))
  have val := first_word M s x first
  have other := (preserve_second M s).trans second
  have joined := join_word M a _ _ val other
  refine ⟨t, partition ▸ merged, ?_⟩
  exact store_word M c _ (narrow_word M b _ joined)

#axiomsClean source
#axiomsClean execute
#axiomsClean first_word
#axiomsClean join_word
#axiomsClean narrow_word
#axiomsClean store_word
#axiomsClean preserve_second
#axiomsClean partition
#axiomsClean observed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateGradientOutput

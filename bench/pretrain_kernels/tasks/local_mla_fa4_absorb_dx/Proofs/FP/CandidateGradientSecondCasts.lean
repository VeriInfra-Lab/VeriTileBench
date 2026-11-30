import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientFirstCasts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientSecondCasts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

open CandidateGradientFirstCasts (Stage stageRows widened)

def offset : Stage → Nat
  | .query => 549
  | .key => 554
  | .value => 559
  | .upstream => 564
  | .output => 569

def inputRegion : Stage → RegionName
  | .query => "candidate_vcat_3"
  | .key => "candidate_vcat_4"
  | .value => "candidate_vbmm_5"
  | .upstream => "candidate_vmm_8"
  | .output => "candidate_vcat_5"

def outputRegion : Stage → RegionName
  | .query => "candidate_vto_copy_44"
  | .key => "candidate_vto_copy_45"
  | .value => "candidate_vto_copy_46"
  | .upstream => "candidate_vto_copy_47"
  | .output => "candidate_vto_copy_48"

private abbrev limits := WitnessBounds.bounds

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let src := inputRegion stage
  let dst := outputRegion stage
  match stage with
  | .query => triton {
      r106_z = tl.arange($(rows))
      r106_value = tl.load($(src) + ((((r106_z / $(192)) % $(128)) * $(1536)) + (((r106_z / $(24576)) % $(8)) * $(192)) + (r106_z % $(192)) + $(196608)), dtype=tl.bfloat16)
      r106_value = r106_value.to(tl.float32)
      r106_value = tl.broadcast_to(r106_value, [$(rows)])
      tl.store($(dst) + r106_z, r106_value)
    }
  | .key => triton {
      r107_z = tl.arange($(rows))
      r107_value = tl.load($(src) + ((((r107_z / $(192)) % $(128)) * $(1536)) + (((r107_z / $(24576)) % $(8)) * $(192)) + (r107_z % $(192)) + $(196608)), dtype=tl.bfloat16)
      r107_value = r107_value.to(tl.float32)
      r107_value = tl.broadcast_to(r107_value, [$(rows)])
      tl.store($(dst) + r107_z, r107_value)
    }
  | .value => triton {
      r108_z = tl.arange($(rows))
      r108_value = tl.load($(src) + ((((r108_z / $(128)) % $(128)) * $(1024)) + (((r108_z / $(16384)) % $(8)) * $(128)) + (r108_z % $(128)) + $(131072)), dtype=tl.bfloat16)
      r108_value = r108_value.to(tl.float32)
      r108_value = tl.broadcast_to(r108_value, [$(rows)])
      tl.store($(dst) + r108_z, r108_value)
    }
  | .upstream => triton {
      r109_z = tl.arange($(rows))
      r109_value = tl.load($(src) + ((((r109_z / $(128)) % $(128)) * $(1024)) + (((r109_z / $(16384)) % $(8)) * $(128)) + (r109_z % $(128)) + $(131072)), dtype=tl.bfloat16)
      r109_value = r109_value.to(tl.float32)
      r109_value = tl.broadcast_to(r109_value, [$(rows)])
      tl.store($(dst) + r109_z, r109_value)
    }
  | .output => triton {
      r110_z = tl.arange($(rows))
      r110_value = tl.load($(src) + ((((r110_z / $(128)) % $(128)) * $(1024)) + (((r110_z / $(16384)) % $(8)) * $(128)) + (r110_z % $(128)) + $(131072)), dtype=tl.bfloat16)
      r110_value = r110_value.to(tl.float32)
      r110_value = tl.broadcast_to(r110_value, [$(rows)])
      tl.store($(dst) + r110_z, r110_value)
    }

def address (stage : Stage) (i : Nat) : Nat :=
  match stage with
  | .query | .key => i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 + 196608
  | .value | .upstream | .output => i / 128 % 128 * 1024 + i / 16384 % 8 * 128 + i % 128 + 131072

theorem address_fit (stage : Stage) (i : Nat) : address stage i < 2 * stageRows stage := by
  cases stage <;> simp only [address, stageRows] <;> omega

theorem source_exact (stage : Stage) :
    (code (stageRows stage) stage).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset stage)).take 5 := by
  cases stage <;> rfl

private def evaluate (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run M (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat]
     try rfl)

private theorem safe (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (src : 2 * stageRows stage ≤ limits (inputRegion stage)) (dst : rows ≤ limits (outputRegion stage)) :
    Safety.traceSafeList M limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [inputRegion, outputRegion, stageRows] at src dst
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    constructor
    · intro i
      exact Nat.lt_of_lt_of_le (by omega) src
    · intro i
      exact i.isLt.trans_le dst

private theorem read_back (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    MemoryAs (evaluate M rows stage s).val (outputRegion stage) rows
      (fun i => widened M (s.mem (inputRegion stage) (address stage i))) := by
  intro i live
  cases stage <;> simp only [evaluate, inputRegion, outputRegion]
  all_goals rw [dense_at rows _ _ _ i live]
  all_goals rfl

attribute [local irreducible] evaluate in
private theorem execute_at (M : Algebra Word) (stage : Stage) (s : State Word) (rows : Nat)
    (reads : 2 * stageRows stage ≤ limits (inputRegion stage))
    (writes : rows ≤ limits (outputRegion stage)) :
    ∃ t, Trace M limits (code rows stage).surfaceBody s t ∧
      MemoryAs t (outputRegion stage) rows (fun i => widened M (s.mem (inputRegion stage) (address stage i))) := by
  let result := evaluate M rows stage s
  have ran : Trace M limits (code rows stage).surfaceBody s result.val :=
    ⟨result.property, safe M rows stage s reads writes⟩
  exact ⟨result.val, ran, read_back M rows stage s⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (M : Algebra Word) (stage : Stage) (s : State Word) :
    ∃ t, Trace M limits ((Kernels.candidate.surfaceBody.drop (offset stage)).take 5) s t ∧
      MemoryAs t (outputRegion stage) (stageRows stage)
        (fun i => widened M (s.mem (inputRegion stage) (address stage i))) := by
  obtain ⟨t, trace, words⟩ := execute_at M stage s (stageRows stage)
    (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
  exact ⟨t, pin trace (source_exact stage), words⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientSecondCasts

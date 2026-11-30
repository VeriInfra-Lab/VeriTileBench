import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientFirstCasts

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

inductive Stage where
  | query | key | value | upstream | output

def offset : Stage → Nat
  | .query => 426
  | .key => 431
  | .value => 436
  | .upstream => 441
  | .output => 446

def inputRegion : Stage → RegionName
  | .query => "candidate_vcat_3"
  | .key => "candidate_vcat_4"
  | .value => "candidate_vbmm_5"
  | .upstream => "candidate_vmm_8"
  | .output => "candidate_vcat_5"

def outputRegion : Stage → RegionName
  | .query => "candidate_vto_copy_36"
  | .key => "candidate_vto_copy_37"
  | .value => "candidate_vto_copy_38"
  | .upstream => "candidate_vto_copy_39"
  | .output => "candidate_vto_copy_40"

private abbrev limits := WitnessBounds.bounds

def stageRows : Stage → Nat
  | .query | .key => 196608
  | .value | .upstream | .output => 131072

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let src := inputRegion stage
  let dst := outputRegion stage
  match stage with
  | .query => triton {
      r80_z = tl.arange($(rows))
      r80_value = tl.load($(src) + ((((r80_z / $(192)) % $(128)) * $(1536)) + (((r80_z / $(24576)) % $(8)) * $(192)) + (r80_z % $(192))), dtype=tl.bfloat16)
      r80_value = r80_value.to(tl.float32)
      r80_value = tl.broadcast_to(r80_value, [$(rows)])
      tl.store($(dst) + r80_z, r80_value)
    }
  | .key => triton {
      r81_z = tl.arange($(rows))
      r81_value = tl.load($(src) + ((((r81_z / $(192)) % $(128)) * $(1536)) + (((r81_z / $(24576)) % $(8)) * $(192)) + (r81_z % $(192))), dtype=tl.bfloat16)
      r81_value = r81_value.to(tl.float32)
      r81_value = tl.broadcast_to(r81_value, [$(rows)])
      tl.store($(dst) + r81_z, r81_value)
    }
  | .value => triton {
      r82_z = tl.arange($(rows))
      r82_value = tl.load($(src) + ((((r82_z / $(128)) % $(128)) * $(1024)) + (((r82_z / $(16384)) % $(8)) * $(128)) + (r82_z % $(128))), dtype=tl.bfloat16)
      r82_value = r82_value.to(tl.float32)
      r82_value = tl.broadcast_to(r82_value, [$(rows)])
      tl.store($(dst) + r82_z, r82_value)
    }
  | .upstream => triton {
      r83_z = tl.arange($(rows))
      r83_value = tl.load($(src) + ((((r83_z / $(128)) % $(128)) * $(1024)) + (((r83_z / $(16384)) % $(8)) * $(128)) + (r83_z % $(128))), dtype=tl.bfloat16)
      r83_value = r83_value.to(tl.float32)
      r83_value = tl.broadcast_to(r83_value, [$(rows)])
      tl.store($(dst) + r83_z, r83_value)
    }
  | .output => triton {
      r84_z = tl.arange($(rows))
      r84_value = tl.load($(src) + ((((r84_z / $(128)) % $(128)) * $(1024)) + (((r84_z / $(16384)) % $(8)) * $(128)) + (r84_z % $(128))), dtype=tl.bfloat16)
      r84_value = r84_value.to(tl.float32)
      r84_value = tl.broadcast_to(r84_value, [$(rows)])
      tl.store($(dst) + r84_z, r84_value)
    }

def address (stage : Stage) (i : Nat) : Nat :=
  match stage with
  | .query | .key => i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192
  | .value | .upstream | .output => i / 128 % 128 * 1024 + i / 16384 % 8 * 128 + i % 128

theorem address_fit (stage : Stage) (i : Nat) : address stage i < 2 * stageRows stage := by
  cases stage <;> simp only [address, stageRows] <;> omega

def widened (M : Algebra Word) (cell : Cell Word) : Cell Word :=
  ⟨.real, M.cast (some .fp32) .bf16 .real (cell.read .bf16)⟩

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientFirstCasts

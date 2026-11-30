import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientFirstCasts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientSecondCasts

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

open CandidateGradientFirstCasts (Stage widened)

def offset : Stage → Nat
  | .query => 565
  | .key => 570
  | .value => 575
  | .upstream => 580
  | .output => 585

def inputRegion : Stage → RegionName
  | .query => "candidate_vcat_5"
  | .key => "candidate_vcat_6"
  | .value => "candidate_vbmm_5"
  | .upstream => "candidate_vmm_8"
  | .output => "candidate_vcat_9"

def outputRegion : Stage → RegionName
  | .query => "candidate_vto_copy_52"
  | .key => "candidate_vto_copy_53"
  | .value => "candidate_vto_copy_54"
  | .upstream => "candidate_vto_copy_55"
  | .output => "candidate_vto_copy_56"

private abbrev limits := WitnessInput.bounds

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let src := inputRegion stage
  let dst := outputRegion stage
  match stage with
  | .query => triton {
      r109_z = tl.arange($(rows))
      r109_value = tl.load($(src) + ((((r109_z / $(256)) % $(128)) * $(2048)) + (((r109_z / $(32768)) % $(8)) * $(256)) + (r109_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r109_value = r109_value.to(tl.float32)
      r109_value = tl.broadcast_to(r109_value, [$(rows)])
      tl.store($(dst) + r109_z, r109_value)
    }
  | .key => triton {
      r110_z = tl.arange($(rows))
      r110_value = tl.load($(src) + ((((r110_z / $(256)) % $(128)) * $(2048)) + (((r110_z / $(32768)) % $(8)) * $(256)) + (r110_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r110_value = r110_value.to(tl.float32)
      r110_value = tl.broadcast_to(r110_value, [$(rows)])
      tl.store($(dst) + r110_z, r110_value)
    }
  | .value => triton {
      r111_z = tl.arange($(rows))
      r111_value = tl.load($(src) + ((((r111_z / $(256)) % $(128)) * $(2048)) + (((r111_z / $(32768)) % $(8)) * $(256)) + (r111_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r111_value = r111_value.to(tl.float32)
      r111_value = tl.broadcast_to(r111_value, [$(rows)])
      tl.store($(dst) + r111_z, r111_value)
    }
  | .upstream => triton {
      r112_z = tl.arange($(rows))
      r112_value = tl.load($(src) + ((((r112_z / $(256)) % $(128)) * $(2048)) + (((r112_z / $(32768)) % $(8)) * $(256)) + (r112_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r112_value = r112_value.to(tl.float32)
      r112_value = tl.broadcast_to(r112_value, [$(rows)])
      tl.store($(dst) + r112_z, r112_value)
    }
  | .output => triton {
      r113_z = tl.arange($(rows))
      r113_value = tl.load($(src) + ((((r113_z / $(256)) % $(128)) * $(2048)) + (((r113_z / $(32768)) % $(8)) * $(256)) + (r113_z % $(256)) + $(262144)), dtype=tl.bfloat16)
      r113_value = r113_value.to(tl.float32)
      r113_value = tl.broadcast_to(r113_value, [$(rows)])
      tl.store($(dst) + r113_z, r113_value)
    }

def address (i : Nat) : Nat := CandidateGradientFirstCasts.address i + 262144

theorem address_fit (i : Nat) : address i < 524288 := by
  have fit := CandidateGradientFirstCasts.address_fit i
  unfold address
  omega

theorem source_exact (stage : Stage) :
    (code 262144 stage).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset stage)).take 5 := by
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
    (src : 524288 ≤ limits (inputRegion stage)) (dst : rows ≤ limits (outputRegion stage)) :
    Safety.traceSafeList M limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [inputRegion, outputRegion] at src dst
  all_goals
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

private theorem read_back (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    MemoryAs (evaluate M rows stage s).val (outputRegion stage) rows
      (fun i => widened M (s.mem (inputRegion stage) (address i))) := by
  intro i live
  cases stage <;> simp only [evaluate, inputRegion, outputRegion]
  all_goals rw [dense_at rows _ _ _ i live]
  all_goals rfl

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (M : Algebra Word) (stage : Stage) (s : State Word) :
    ∃ t, Trace M limits ((Kernels.candidate.surfaceBody.drop (offset stage)).take 5) s t ∧
      MemoryAs t (outputRegion stage) 262144 (fun i => widened M (s.mem (inputRegion stage) (address i))) := by
  let result := evaluate M 262144 stage s
  have ran : Trace M limits (code 262144 stage).surfaceBody s result.val :=
    ⟨result.property, safe M 262144 stage s (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩
  exact ⟨result.val, pin ran (source_exact stage), read_back M 262144 stage s⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientSecondCasts

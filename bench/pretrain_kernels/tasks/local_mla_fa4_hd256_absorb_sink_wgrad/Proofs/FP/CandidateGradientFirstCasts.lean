import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientFirstCasts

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
  | .query => 456
  | .key => 461
  | .value => 466
  | .upstream => 471
  | .output => 476

def inputRegion : Stage → RegionName
  | .query => "candidate_vcat_5"
  | .key => "candidate_vcat_6"
  | .value => "candidate_vbmm_5"
  | .upstream => "candidate_vmm_8"
  | .output => "candidate_vcat_9"

def outputRegion : Stage → RegionName
  | .query => "candidate_vto_copy_43"
  | .key => "candidate_vto_copy_44"
  | .value => "candidate_vto_copy_45"
  | .upstream => "candidate_vto_copy_46"
  | .output => "candidate_vto_copy_47"

private abbrev limits := WitnessInput.bounds

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let src := inputRegion stage
  let dst := outputRegion stage
  match stage with
  | .query => triton {
      r86_z = tl.arange($(rows))
      r86_value = tl.load($(src) + ((((r86_z / $(256)) % $(128)) * $(2048)) + (((r86_z / $(32768)) % $(8)) * $(256)) + (r86_z % $(256))), dtype=tl.bfloat16)
      r86_value = r86_value.to(tl.float32)
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(dst) + r86_z, r86_value)
    }
  | .key => triton {
      r87_z = tl.arange($(rows))
      r87_value = tl.load($(src) + ((((r87_z / $(256)) % $(128)) * $(2048)) + (((r87_z / $(32768)) % $(8)) * $(256)) + (r87_z % $(256))), dtype=tl.bfloat16)
      r87_value = r87_value.to(tl.float32)
      r87_value = tl.broadcast_to(r87_value, [$(rows)])
      tl.store($(dst) + r87_z, r87_value)
    }
  | .value => triton {
      r88_z = tl.arange($(rows))
      r88_value = tl.load($(src) + ((((r88_z / $(256)) % $(128)) * $(2048)) + (((r88_z / $(32768)) % $(8)) * $(256)) + (r88_z % $(256))), dtype=tl.bfloat16)
      r88_value = r88_value.to(tl.float32)
      r88_value = tl.broadcast_to(r88_value, [$(rows)])
      tl.store($(dst) + r88_z, r88_value)
    }
  | .upstream => triton {
      r89_z = tl.arange($(rows))
      r89_value = tl.load($(src) + ((((r89_z / $(256)) % $(128)) * $(2048)) + (((r89_z / $(32768)) % $(8)) * $(256)) + (r89_z % $(256))), dtype=tl.bfloat16)
      r89_value = r89_value.to(tl.float32)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(dst) + r89_z, r89_value)
    }
  | .output => triton {
      r90_z = tl.arange($(rows))
      r90_value = tl.load($(src) + ((((r90_z / $(256)) % $(128)) * $(2048)) + (((r90_z / $(32768)) % $(8)) * $(256)) + (r90_z % $(256))), dtype=tl.bfloat16)
      r90_value = r90_value.to(tl.float32)
      r90_value = tl.broadcast_to(r90_value, [$(rows)])
      tl.store($(dst) + r90_z, r90_value)
    }

def address (i : Nat) : Nat := i / 256 % 128 * 2048 + i / 32768 % 8 * 256 + i % 256

theorem address_fit (i : Nat) : address i < 262144 := by
  unfold address
  omega

def widened (M : Algebra Word) (cell : Cell Word) : Cell Word :=
  ⟨.real, M.cast (some .fp32) .bf16 .real (cell.read .bf16)⟩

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
    (src : 262144 ≤ limits (inputRegion stage)) (dst : rows ≤ limits (outputRegion stage)) :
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientFirstCasts

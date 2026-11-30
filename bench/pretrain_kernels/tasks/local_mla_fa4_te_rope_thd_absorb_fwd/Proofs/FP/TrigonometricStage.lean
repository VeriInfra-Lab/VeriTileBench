import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricStage

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp model read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | referenceCosine
  | referenceSine
  | queryCosine
  | querySine
  | keyCosine
  | keySine

structure Ports where
  input : RegionName
  output : RegionName
  offset : Nat
  candidate : Bool

def ports : Stage → Ports
  | .referenceCosine => ⟨"vcat_1", "vcos", 127, Bool.false⟩
  | .referenceSine => ⟨"vcat_1", "vsin", 137, Bool.false⟩
  | .queryCosine => ⟨"candidate_vcat_5", "candidate_vcos_2", 216, Bool.true⟩
  | .querySine => ⟨"candidate_vcat_5", "candidate_vsin_2", 226, Bool.true⟩
  | .keyCosine => ⟨"candidate_vcat_6", "candidate_vcos_3", 266, Bool.true⟩
  | .keySine => ⟨"candidate_vcat_6", "candidate_vsin_3", 276, Bool.true⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let input := (ports stage).input
  let output := (ports stage).output
  match stage with
  | .referenceCosine => triton {
      r26_z = tl.arange($(rows))
      r26_value = tl.cos(tl.load($(input) + ((((r26_z / $(64)) % $(128)) * $(64)) + (r26_z % $(64))), dtype=tl.float32))
      r26_value = r26_value.to(tl.float32)
      r26_value = tl.broadcast_to(r26_value, [$(rows)])
      tl.store($(output) + r26_z, r26_value)
    }
  | .referenceSine => triton {
      r28_z = tl.arange($(rows))
      r28_value = tl.sin(tl.load($(input) + ((((r28_z / $(64)) % $(128)) * $(64)) + (r28_z % $(64))), dtype=tl.float32))
      r28_value = r28_value.to(tl.float32)
      r28_value = tl.broadcast_to(r28_value, [$(rows)])
      tl.store($(output) + r28_z, r28_value)
    }
  | .queryCosine => triton {
      r41_z = tl.arange($(rows))
      r41_value = tl.cos(tl.load($(input) + ((((r41_z / $(64)) % $(128)) * $(64)) + (r41_z % $(64))), dtype=tl.float32))
      r41_value = r41_value.to(tl.float32)
      r41_value = tl.broadcast_to(r41_value, [$(rows)])
      tl.store($(output) + r41_z, r41_value)
    }
  | .querySine => triton {
      r43_z = tl.arange($(rows))
      r43_value = tl.sin(tl.load($(input) + ((((r43_z / $(64)) % $(128)) * $(64)) + (r43_z % $(64))), dtype=tl.float32))
      r43_value = r43_value.to(tl.float32)
      r43_value = tl.broadcast_to(r43_value, [$(rows)])
      tl.store($(output) + r43_z, r43_value)
    }
  | .keyCosine => triton {
      r51_z = tl.arange($(rows))
      r51_value = tl.cos(tl.load($(input) + ((((r51_z / $(64)) % $(128)) * $(64)) + (r51_z % $(64))), dtype=tl.float32))
      r51_value = r51_value.to(tl.float32)
      r51_value = tl.broadcast_to(r51_value, [$(rows)])
      tl.store($(output) + r51_z, r51_value)
    }
  | .keySine => triton {
      r53_z = tl.arange($(rows))
      r53_value = tl.sin(tl.load($(input) + ((((r53_z / $(64)) % $(128)) * $(64)) + (r53_z % $(64))), dtype=tl.float32))
      r53_value = r53_value.to(tl.float32)
      r53_value = tl.broadcast_to(r53_value, [$(rows)])
      tl.store($(output) + r53_z, r53_value)
    }

def sourceCode (shifted : Bool) (stage : Stage) : List ComputeStmt :=
  let body := if (ports stage).candidate then SourceLayout.candidateBody shifted
    else SourceLayout.referenceBody shifted
  (body.drop (ports stage).offset).take 5

theorem source (shifted : Bool) (stage : Stage) :
    (code 8192 stage).surfaceBody = sourceCode shifted stage := by
  cases shifted <;> cases stage <;> rfl

def evaluate (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model M) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ports, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (limits : RegionName → Nat) (read : 8192 ≤ limits (ports stage).input) (write : rows ≤ limits (ports stage).output) :
    Safety.traceSafeList (model M) limits (code rows stage).surfaceBody s := by
  cases stage <;>
    simp [code, ports, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by omega) read

def word (stage : Stage) (angle : FP.Value .fp32) : FP.Value .fp32 :=
  match stage with
  | .referenceCosine | .queryCosine | .keyCosine => TrigonometricProfile.cosine angle
  | .referenceSine | .querySine | .keySine => TrigonometricProfile.sine angle

theorem first_row (rest : Algebra Word) (rows : Nat) (stage : Stage)
    (s : State Word) (fits : 64 ≤ rows) (angles : Nat → FP.Value .fp32)
    (data : MemoryAs s (ports stage).input 64 (fun i => fp (angles i))) :
    MemoryAs (evaluate (TrigonometricProfile.primitive rest) rows stage s).val (ports stage).output 64
      (fun i => fp (word stage (angles i))) := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  cases stage <;>
    (simp only [evaluate, ports]
     rw [dense_at rows _ _ _ i (inside.trans_le fits)]
     simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
       Fin.val_mk, canonical_fp32_load]
     have cell := data i inside
     simp only [ports] at cell
     rw [address, cell, read_fp]
     first
     | rw [TrigonometricProfile.cosine_read rest] <;> rfl
     | rw [TrigonometricProfile.sine_read rest] <;> rfl)

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricStage

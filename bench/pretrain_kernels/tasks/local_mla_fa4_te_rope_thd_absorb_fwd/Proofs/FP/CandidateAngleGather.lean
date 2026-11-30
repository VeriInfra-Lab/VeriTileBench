import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAngleGather

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp model canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (out : RegionName) : ComputeKernel :=
  let candidate_vmul_18_ptr : RegionName := "candidate_vmul_18"
  let candidate_vcat_5_ptr : RegionName := out
  triton {
    r40_z = tl.arange($(rows))
    r40_value = tl.where(((r40_z / $(64)) % $(128)) < $(48), tl.load($(candidate_vmul_18_ptr) + ((((((r40_z / $(64)) % $(128)) - $(0)) % $(64)) * $(32)) + ((((((((r40_z / $(64)) % $(128)) - $(0)) % $(64)) * $(64)) + (r40_z % $(64))) / $(2)) % $(32))), dtype=tl.float32), tl.where(((r40_z / $(64)) % $(128)) < $(64), tl.load($(candidate_vmul_18_ptr) + ((((((r40_z / $(64)) % $(128)) - $(48)) % $(64)) * $(32)) + ((((((((r40_z / $(64)) % $(128)) - $(48)) % $(64)) * $(64)) + (r40_z % $(64))) / $(2)) % $(32))), dtype=tl.float32), tl.load($(candidate_vmul_18_ptr) + ((((((r40_z / $(64)) % $(128)) - $(64)) % $(64)) * $(32)) + ((((((((r40_z / $(64)) % $(128)) - $(64)) % $(64)) * $(64)) + (r40_z % $(64))) / $(2)) % $(32))), dtype=tl.float32)))
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(candidate_vcat_5_ptr) + r40_z, r40_value)
  }

theorem query_source (shifted : Bool) :
    (code 8192 "candidate_vcat_5").surfaceBody =
      ((SourceLayout.candidateBody shifted).drop 211).take 5 := by
  cases shifted <;> rfl

def keyNames : Renaming :=
  ⟨(List.formPerm (["r40_z", "r50_z"] : List RegName))
      |>.trans (List.formPerm (["r40_value", "r50_value"] : List RegName)),
    Equiv.refl _⟩

private theorem key_concrete :
    ProgramCorrespondence keyNames (code 8192 "candidate_vcat_6").surfaceBody
      ((SourceLayout.candidateBody Bool.false).drop 261 |>.take 5) := by
  prove_register_correspondence

theorem key_source (shifted : Bool) :
    ProgramCorrespondence keyNames (code 8192 "candidate_vcat_6").surfaceBody
      ((SourceLayout.candidateBody shifted).drop 261 |>.take 5) := by
  cases shifted <;> exact key_concrete

def evaluate (rest : Algebra Word) (rows : Nat) (out : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (code rows out).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (out : RegionName) (s : State Word)
    (limits : RegionName → Nat) (read : 2048 ≤ limits "candidate_vmul_18") (write : rows ≤ limits out) :
    Safety.traceSafeList (model rest) limits (code rows out).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by omega) read

theorem first_row (rest : Algebra Word) (rows : Nat) (out : RegionName) (s : State Word)
    (fits : 64 ≤ rows) (angle : Fin 32 → FP.Value .fp32)
    (input : OriginLanes s "candidate_vmul_18" angle) :
    MemoryAs (evaluate rest rows out s).val out 64
      (fun i => fp (angle ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩)) := by
  intro i inside
  let lane : Fin 32 := ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩
  simp only [evaluate]
  rw [dense_at rows out _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have origin : i / 64 = 0 := by omega
  have column : i % 64 = i := Nat.mod_eq_of_lt inside
  rw [origin, column]
  simp only [Nat.zero_sub, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
    show 0 < 48 by decide, decide_true, if_true]
  rw [input lane, read_fp] <;> rfl

#axiomsClean query_source
#axiomsClean key_concrete
#axiomsClean key_source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAngleGather

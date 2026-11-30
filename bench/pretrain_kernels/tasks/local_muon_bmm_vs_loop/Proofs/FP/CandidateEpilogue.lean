import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.Publish

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue

open VeriTile Triton FP.Structural FP.DenseRoundtrip FP.PointwiseScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def decaySourceAt (width : Nat) (register : String) : ComputeKernel :=
  let parameter : RegionName := "parameter0"
  let decay : RegionName := "candidate_vmul"
  muon_register_template ["r20_z" => register ++ "_z", "r20_value" => register ++ "_value"]
  (triton {
    r20_z = tl.arange($(width))
    r20_value = (tl.load($(parameter) + ((((r20_z / $(32768)) % $(4)) * $(32768)) + (((r20_z / $(128)) % $(256)) * $(128)) + (r20_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.9999, tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(width)])
    tl.store($(decay) + r20_z, r20_value)
  })

def updateSourceAt (width : Nat) (register : String) (matrix : RegionName) : ComputeKernel :=
  let decay : RegionName := "candidate_vmul"
  let result : RegionName := "candidate_vadd"
  muon_register_template ["r21_z" => register ++ "_z", "r21_value" => register ++ "_value"]
  (triton {
    r21_z = tl.arange($(width))
    r21_value = (tl.load($(decay) + ((((r21_z / $(32768)) % $(4)) * $(32768)) + (((r21_z / $(128)) % $(256)) * $(128)) + (r21_z % $(128))), dtype=tl.bfloat16) + (tl.load($(matrix) + ((((r21_z / $(32768)) % $(4)) * $(32768)) + ((r21_z % $(128)) * $(256)) + ((r21_z / $(128)) % $(256))), dtype=tl.bfloat16) * -0.032))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(width)])
    tl.store($(result) + r21_z, r21_value)
  })

def decayRunAt (M : Algebra Carrier) (width : Nat) (register : String) (s : State Carrier) :
    {t : State Carrier // run M (decaySourceAt width register).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [decaySourceAt,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
  rfl

def updateRunAt (M : Algebra Carrier) (width : Nat) (register : String) (matrix : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (updateSourceAt width register matrix).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [updateSourceAt,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
  rfl

theorem decay_safe_at (M : Algebra Carrier) (width : Nat) (register : String) (s : State Carrier)
    (bounds : RegionName → Nat) (fits : width ≤ 131072)
    (parameter : 131072 ≤ bounds "parameter0") (output : width ≤ bounds "candidate_vmul") :
    Safety.traceSafeList M bounds (decaySourceAt width register).surfaceBody s := by
  simp [decaySourceAt,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  constructor
  · intro i
    have inside := i.isLt.trans_le fits
    rw [Publish.address ⟨i.val,inside⟩]
    exact inside.trans_le parameter
  · intro i
    exact i.isLt.trans_le output

theorem update_safe_at (M : Algebra Carrier) (width : Nat) (register : String) (matrix : RegionName) (s : State Carrier)
    (bounds : RegionName → Nat) (fits : width ≤ 131072)
    (decay : 131072 ≤ bounds "candidate_vmul") (polynomial : 131072 ≤ bounds matrix)
    (output : width ≤ bounds "candidate_vadd") :
    Safety.traceSafeList M bounds (updateSourceAt width register matrix).surfaceBody s := by
  simp [updateSourceAt,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt.trans_le fits
    first
    | exact i.isLt.trans_le output
    | rw [Publish.address ⟨i.val,inside⟩]
      exact inside.trans_le decay
    | exact Nat.lt_of_lt_of_le (by omega) polynomial

theorem decay_frame_at (M : Algebra Carrier) (width : Nat) (register : String) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vmul" ∨ width ≤ i) :
    (decayRunAt M width register s).val.mem r i = s.mem r i := by
  simp only [decayRunAt]
  exact dense_frame width "candidate_vmul" _ _ r i outside

theorem update_frame_at (M : Algebra Carrier) (width : Nat) (register : String) (matrix : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vadd" ∨ width ≤ i) :
    (updateRunAt M width register matrix s).val.mem r i = s.mem r i := by
  simp only [updateRunAt]
  exact dense_frame width "candidate_vadd" _ _ r i outside

theorem decay_typed_at (M : Algebra Carrier) (width : Nat) (register : String) (s : State Carrier)
    (i : Nat) (inside : i < width) :
    Cell.mk .bf16 (((decayRunAt M width register s).val.mem "candidate_vmul" i).read .bf16) =
      (decayRunAt M width register s).val.mem "candidate_vmul" i := by
  simp only [decayRunAt]
  rw [dense_at width "candidate_vmul" _ _ _ inside]
  rfl

#axiomsClean decay_typed_at

theorem update_typed_at (M : Algebra Carrier) (width : Nat) (register : String) (matrix : RegionName) (s : State Carrier)
    (i : Nat) (inside : i < width) :
    Cell.mk .bf16 (((updateRunAt M width register matrix s).val.mem "candidate_vadd" i).read .bf16) =
      (updateRunAt M width register matrix s).val.mem "candidate_vadd" i := by
  simp only [updateRunAt]
  rw [dense_at width "candidate_vadd" _ _ _ inside]
  rfl

#axiomsClean update_typed_at

/-- Pin the register names and matrix region used by the five-step schedule. -/
abbrev decaySource (width : Nat) := decaySourceAt width "r20"
abbrev updateSource (width : Nat) := updateSourceAt width "r21" "candidate_vbaddbmm_9"

theorem decay_exact : (decaySource 131072).surfaceBody = StageSources.candidateStages[20]! := rfl
theorem update_exact : (updateSource 131072).surfaceBody = StageSources.candidateStages[21]! := rfl

abbrev decayRun (M : Algebra Carrier) (width : Nat) := decayRunAt M width "r20"
abbrev updateRun (M : Algebra Carrier) (width : Nat) := updateRunAt M width "r21" "candidate_vbaddbmm_9"
abbrev decay_safe (M : Algebra Carrier) (width : Nat) := decay_safe_at M width "r20"
abbrev update_safe (M : Algebra Carrier) (width : Nat) := update_safe_at M width "r21" "candidate_vbaddbmm_9"
abbrev decay_frame (M : Algebra Carrier) (width : Nat) := decay_frame_at M width "r20"
abbrev update_frame (M : Algebra Carrier) (width : Nat) := update_frame_at M width "r21" "candidate_vbaddbmm_9"
abbrev decay_typed (M : Algebra Carrier) (width : Nat) := decay_typed_at M width "r20"
abbrev update_typed (M : Algebra Carrier) (width : Nat) := update_typed_at M width "r21" "candidate_vbaddbmm_9"

#axiomsClean decayRunAt
#axiomsClean updateRunAt
#axiomsClean decay_safe_at
#axiomsClean update_safe_at
#axiomsClean decay_frame_at
#axiomsClean update_frame_at

#axiomsClean decay_exact
#axiomsClean update_exact
#axiomsClean decayRun
#axiomsClean updateRun
#axiomsClean decay_safe
#axiomsClean update_safe
#axiomsClean decay_frame
#axiomsClean update_frame

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue

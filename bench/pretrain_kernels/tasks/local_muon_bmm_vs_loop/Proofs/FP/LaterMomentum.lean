import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalEpilogueScatter
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.FirstMomentum
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.SecondMomentum
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalPolynomialStages

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum

open VeriTile Triton FP FP.Structural FP.PointwiseScratch
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open OriginalPolynomialStages (scratch)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

/-- Scratch buffer holding the earlier slice updates before group `g`. -/
def previous (g : Fin 4) : RegionName := scratch "vselect_scatter" ((g.val - 1) * 3)

def next (g : Fin 4) : RegionName := scratch "vselect_scatter" (g.val * 3)

def computed (g : Fin 4) : RegionName := scratch "vlerp" (g.val * 2)

def input (g : Fin 4) : RegionName := scratch "vlerp" (g.val * 2 + 1)

def stem (g : Fin 4) (offset : Nat) := "r" ++ toString (g.val * 25 + offset)

theorem group_positive (g : Fin 4) (nonzero : g.val ≠ 0) : 0 < g.val := Nat.pos_of_ne_zero nonzero

def accumulateSource (width : Nat) (register : String) (group : Fin 4)
    (previousBuffer output : RegionName) : ComputeKernel :=
  let gradients : RegionName := "input0"
  muon_register_template ["r25_z" => register ++ "_z", "r25_value" => register ++ "_value"]
  (triton {
    r25_z = tl.arange($(width))
    r25_value = (tl.load($(previousBuffer) + ((((r25_z / $(128)) % $(256)) * $(128)) + (r25_z % $(128)) + $(group.val * 32768)), dtype=tl.bfloat16) + (tl.load($(gradients) + ((((r25_z / $(128)) % $(256)) * $(128)) + (r25_z % $(128)) + $(group.val * 32768)), dtype=tl.bfloat16) - tl.load($(previousBuffer) + ((((r25_z / $(128)) % $(256)) * $(128)) + (r25_z % $(128)) + $(group.val * 32768)), dtype=tl.bfloat16)) * 0.050000000000000044)
    r25_value = r25_value.to(tl.bfloat16)
    r25_value = tl.broadcast_to(r25_value, [$(width)])
    tl.store($(output) + r25_z, r25_value)
  })

theorem accumulate_exact (g : Fin 4) (nonzero : g.val ≠ 0) :
    (accumulateSource 32768 (stem g 0) g (previous g) (computed g)).surfaceBody =
      StageSources.originalStages[g.val * 25 + 0]! := by
  fin_cases g
  · exact (nonzero rfl).elim
  · rfl
  · rfl
  · rfl

def accumulateRun (M : Algebra Carrier) (width : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (accumulateSource width register g previousBuffer output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [accumulateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
  rfl

theorem accumulate_safe (M : Algebra Carrier) (width : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (previousFits : 131072 ≤ bounds previousBuffer) (inputsFit : 131072 ≤ bounds "input0")
    (outputFits : width ≤ bounds output) :
    Safety.traceSafeList M bounds (accumulateSource width register g previousBuffer output).surfaceBody s := by
  simp [accumulateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := g.isLt
    first
    | exact i.isLt.trans_le outputFits
    | exact Nat.lt_of_lt_of_le (by omega) inputsFit
    | exact Nat.lt_of_lt_of_le (by omega) previousFits

theorem accumulate_frame (M : Algebra Carrier) (width : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ width ≤ i) :
    (accumulateRun M width register g previousBuffer output s).val.mem r i = s.mem r i := by
  simp only [accumulateRun]
  exact FP.DenseRoundtrip.dense_frame width output _ _ r i outside

#axiomsClean accumulate_exact
#axiomsClean accumulate_safe
#axiomsClean accumulate_frame

def interpolateSource (width : Nat) (register : String) (group : Fin 4)
    (previousBuffer output : RegionName) : ComputeKernel :=
  let gradients : RegionName := "input0"
  muon_register_template ["r27_z" => register ++ "_z", "r27_value" => register ++ "_value"]
  (triton {
    r27_z = tl.arange($(width))
    r27_value = (tl.load($(gradients) + ((((r27_z / $(128)) % $(256)) * $(128)) + (r27_z % $(128)) + $(group.val * 32768)), dtype=tl.bfloat16) + (tl.load($(previousBuffer) + ((((r27_z / $(128)) % $(256)) * $(128)) + (r27_z % $(128)) + $(group.val * 32768)), dtype=tl.bfloat16) - tl.load($(gradients) + ((((r27_z / $(128)) % $(256)) * $(128)) + (r27_z % $(128)) + $(group.val * 32768)), dtype=tl.bfloat16)) * 0.95)
    r27_value = r27_value.to(tl.bfloat16)
    r27_value = tl.broadcast_to(r27_value, [$(width)])
    tl.store($(output) + r27_z, r27_value)
  })

theorem interpolate_exact (g : Fin 4) (nonzero : g.val ≠ 0) :
    (interpolateSource 32768 (stem g 2) g (next g) (input g)).surfaceBody =
      StageSources.originalStages[g.val * 25 + 2]! := by
  fin_cases g
  · exact (nonzero rfl).elim
  · rfl
  · rfl
  · rfl

def interpolateRun (M : Algebra Carrier) (width : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (interpolateSource width register g previousBuffer output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [interpolateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
  rfl

theorem interpolate_safe (M : Algebra Carrier) (width : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (previousFits : 131072 ≤ bounds previousBuffer) (inputsFit : 131072 ≤ bounds "input0")
    (outputFits : width ≤ bounds output) :
    Safety.traceSafeList M bounds (interpolateSource width register g previousBuffer output).surfaceBody s := by
  simp [interpolateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,
    State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := g.isLt
    first
    | exact i.isLt.trans_le outputFits
    | exact Nat.lt_of_lt_of_le (by omega) inputsFit
    | exact Nat.lt_of_lt_of_le (by omega) previousFits

theorem interpolate_frame (M : Algebra Carrier) (width : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ width ≤ i) :
    (interpolateRun M width register g previousBuffer output s).val.mem r i = s.mem r i := by
  simp only [interpolateRun]
  exact FP.DenseRoundtrip.dense_frame width output _ _ r i outside

#axiomsClean interpolate_exact
#axiomsClean interpolate_safe
#axiomsClean interpolate_frame

theorem scatter_exact (g : Fin 4) (nonzero : g.val ≠ 0) :
    (OriginalEpilogueScatter.source 131072 (stem g 1) g (previous g) (computed g) (next g)).surfaceBody =
      StageSources.originalStages[g.val * 25 + 1]! := by
  fin_cases g
  · exact (nonzero rfl).elim
  · rfl
  · rfl
  · rfl

#axiomsClean scatter_exact

theorem accumulate_agrees (M : Algebra Carrier) (width fullWidth : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s t : State Carrier) (i : Fin width)
    (small : width ≤ 32768) (big : fullWidth ≤ 131072) (within : g.val * 32768 + i.val < fullWidth)
    (inputs : s.mem "input0" (g.val * 32768 + i.val) = t.mem "input0" (g.val * 32768 + i.val))
    (momentum : (s.mem previousBuffer (g.val * 32768 + i.val)).read .bf16 =
      M.cast none .real .bf16 (M.literal none .real 0.0)) :
    (accumulateRun M width register g previousBuffer output s).val.mem output i.val =
      (FirstMomentum.runCandidate M fullWidth t).val.mem "candidate_vlerp" (g.val * 32768 + i.val) := by
  have narrow := i.isLt.trans_le small
  have localAddr : i.val / 128 % 256 * 128 + i.val % 128 = i.val := by omega
  have whole := Publish.address ⟨g.val * 32768 + i.val,within.trans_le big⟩
  simp only [Fin.val_mk] at whole
  simp only [accumulateRun,FirstMomentum.runCandidate]
  rw [dense_at width output _ _ i.val i.isLt, dense_at fullWidth "candidate_vlerp" _ _ _ within]
  simp only [Fin.val_mk,Prod.fst]
  rw [localAddr,whole,Nat.add_comm i.val,inputs,momentum]

#axiomsClean accumulate_agrees

theorem interpolate_agrees (M : Algebra Carrier) (width fullWidth : Nat) (register : String) (g : Fin 4)
    (previousBuffer output : RegionName) (s t : State Carrier) (i : Fin width)
    (small : width ≤ 32768) (big : fullWidth ≤ 131072) (within : g.val * 32768 + i.val < fullWidth)
    (inputs : s.mem "input0" (g.val * 32768 + i.val) = t.mem "input0" (g.val * 32768 + i.val))
    (momentum : (s.mem previousBuffer (g.val * 32768 + i.val)).read .bf16 =
      (t.mem "candidate_vlerp" (g.val * 32768 + i.val)).read .bf16) :
    (interpolateRun M width register g previousBuffer output s).val.mem output i.val =
      (SecondMomentum.runCandidate M fullWidth t).val.mem "candidate_vlerp_1" (g.val * 32768 + i.val) := by
  have narrow := i.isLt.trans_le small
  have localAddr : i.val / 128 % 256 * 128 + i.val % 128 = i.val := by omega
  have whole := Publish.address ⟨g.val * 32768 + i.val,within.trans_le big⟩
  simp only [Fin.val_mk] at whole
  simp only [interpolateRun,SecondMomentum.runCandidate]
  rw [dense_at width output _ _ i.val i.isLt, dense_at fullWidth "candidate_vlerp_1" _ _ _ within]
  simp only [Fin.val_mk,Prod.fst]
  rw [localAddr,whole,Nat.add_comm i.val,inputs,momentum]

#axiomsClean interpolate_agrees


end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum

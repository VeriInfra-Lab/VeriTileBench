import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalFirstMomentum
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalLerp

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph
open VeriTile.Triton.FP.PermutePair (Word store16)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

inductive Kind where
  | firstShifted
  | secondBase
  | secondShifted

def Kind.coefficient : Kind → FP.Value .bf16
  | .firstShifted => to16 smooth
  | _ => to16 momentum

def code (stem : String) (base target output : RegionName) (rows cols group : Nat) :
    Kind → ComputeKernel
  | .firstShifted => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"] (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(base) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols)) + $(35904*group)), dtype=tl.bfloat16) + (tl.load($(target) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols)) + $(35904*group)), dtype=tl.bfloat16) - tl.load($(base) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols)) + $(35904*group)), dtype=tl.bfloat16)) * 0.050000000000000044)
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })
  | .secondBase => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"] (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(base) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols))), dtype=tl.bfloat16) + (tl.load($(target) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols))), dtype=tl.bfloat16) - tl.load($(base) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols))), dtype=tl.bfloat16)) * 0.95)
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })
  | .secondShifted => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"] (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(base) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols)) + $(35904*group)), dtype=tl.bfloat16) + (tl.load($(target) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols)) + $(35904*group)), dtype=tl.bfloat16) - tl.load($(base) + ((((p_z / $(cols)) % $(35904/cols)) * $(cols)) + (p_z % $(cols)) + $(35904*group)), dtype=tl.bfloat16)) * 0.95)
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })

structure Stage where
  number : Nat
  base : RegionName
  target : RegionName
  output : RegionName
  group : Nat
  kind : Kind

def stages : List Stage := [
  ⟨2,"input0","vselect_scatter","vlerp_1",0,.secondBase⟩,
  ⟨25,"vselect_scatter","input0","vlerp_2",1,.firstShifted⟩,
  ⟨27,"input0","vselect_scatter_3","vlerp_3",1,.secondShifted⟩,
  ⟨50,"vselect_scatter_3","input0","vlerp_4",2,.firstShifted⟩,
  ⟨52,"input0","vselect_scatter_6","vlerp_5",2,.secondShifted⟩]

def stageCode (stage : Stage) (cols : Nat) : ComputeKernel :=
  code ("r" ++ toString stage.number) stage.base stage.target stage.output 35904 cols stage.group stage.kind

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i] 136).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i] 264).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

def execute (rest : Algebra Word) (stem : String) (base target output : RegionName)
    (rows cols group : Nat) (kind : Kind) (s : State Word) :
    {t : State Word // run (model rest) (code stem base target output rows cols group kind).surfaceBody s =
      some t} := by
  cases kind
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (stem : String) (base target output : RegionName)
    (rows cols group : Nat) (kind : Kind) (layout : cols = 136 ∨ cols = 264) (groupFit : group < 3)
    (s : State Word) (b : RegionName → Nat)
    (baseFit : 107712 ≤ b base) (targetFit : 107712 ≤ b target) (out : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (code stem base target output rows cols group kind).surfaceBody s := by
  cases kind <;> rcases layout with rfl | rfl <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) baseFit
    | exact Nat.lt_of_lt_of_le (by omega) targetFit

theorem frame (rest : Algebra Word) (stem : String) (base target output : RegionName)
    (rows cols group : Nat) (kind : Kind) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ output ∨ rows ≤ i) :
    (execute rest stem base target output rows cols group kind s).val.mem r i=s.mem r i := by
  cases kind <;> exact DenseRoundtrip.dense_frame rows output _ _ r i outside

def lerp (kind : Kind) (base target : FP.Value .bf16) : FP.Value .bf16 :=
  FP.add .ieeeValue base (FP.mul .ieeeValue (FP.sub .ieeeValue target base) kind.coefficient)

theorem first_zero : lerp .firstShifted zero16 gradient = zero16 := first_words.1

theorem second_zero (groupZero : Bool) :
    lerp (if groupZero then .secondBase else .secondShifted) gradient zero16 = zero16 := by
  cases groupZero <;>
    change FP.add .ieeeValue gradient (FP.mul .ieeeValue (FP.sub .ieeeValue zero16 gradient) (to16 momentum)) = zero16
  all_goals simpa only [referenceMomentum, first_words.1] using momentum_words.1

theorem words (rest : Algebra Word) (stem : String) (base target output : RegionName)
    (rows cols group : Nat) (kind : Kind) (layout : cols = 136 ∨ cols = 264) (groupFit : group < 3)
    (s : State Word) (a b : FP.Value .bf16)
    (baseWords : ∀ i < 107712, s.mem base i = Cell.mk .bf16 (store16 a))
    (targetWords : ∀ i < 107712, s.mem target i = Cell.mk .bf16 (store16 b)) :
    ∀ i < rows, (execute rest stem base target output rows cols group kind s).val.mem output i =
      Cell.mk .bf16 (store16 (lerp kind a b)) := by
  have fit (i : Nat) (offset : Nat) (hn : offset ≤ group * 35904) :
      i / cols % (35904 / cols) * cols + i % cols + offset < 107712 := by
    rcases layout with rfl | rfl <;> omega
  intro i inside
  have noOffset : i / cols % (35904 / cols) * cols + i % cols < 107712 := by
    simpa only [Nat.add_zero] using fit i 0 (Nat.zero_le _)
  cases kind <;> simp only [execute]
  all_goals
    rw [PointwiseScratch.dense_at rows output _ _ i inside]
    try simp only [numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex,
      integralMod, integralFloorDiv, ofFloat, toFloat, Fin.val_mk]
    first
    | rw [baseWords _ (fit i _ (by omega)), targetWords _ (fit i _ (by omega))]
    | rw [baseWords _ noOffset, targetWords _ noOffset]
    simp only [Cell.read_same]
    norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel,
      sourceLiteral, Kind.coefficient, lerp] <;> rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean first_zero
#axiomsClean second_zero
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalLerp

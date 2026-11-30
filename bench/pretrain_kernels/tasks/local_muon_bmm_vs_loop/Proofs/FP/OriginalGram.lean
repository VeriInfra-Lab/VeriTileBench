import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.ReductionModel
import bench.pretrain_kernels.tasks.local_muon_syrk_gram.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram

open VeriTile Triton FP FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier dot_supported)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1700
attribute [local irreducible] TileShape.allIndices List.finRange values

abbrev model (rest : Algebra Carrier) : Algebra Carrier :=
  ReductionModel.model (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model rest)

namespace Parameterized

def source (stem : String) (vdiv_ptr vmm_ptr : RegionName) : ComputeKernel :=
  muon_register_template [
    "r6_row" => stem ++ "_row", "r6_col" => stem ++ "_col", "r6_lane" => stem ++ "_lane",
    "r6_left" => stem ++ "_left", "r6_right" => stem ++ "_right", "r6_value" => stem ++ "_value"]
  (triton {
    r6_row = tl.arange($(128))
    r6_col = tl.arange($(128))
    r6_lane = tl.arange($(256))
    r6_left = tl.load($(vdiv_ptr) + (((r6_row[:, None] % $(128)) * $(256)) + (r6_lane[None, :] % $(256))), dtype=tl.bfloat16)
    r6_right = tl.load($(vdiv_ptr) + (((r6_col[None, :] % $(128)) * $(256)) + (r6_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r6_value = tl.dot(r6_left, r6_right)
    r6_value = r6_value.to(tl.bfloat16)
    tl.store($(vmm_ptr) + ((r6_row[:, None] * $(128)) + r6_col[None, :]), r6_value)
  })

theorem source_exact :
    (source "r6" "vdiv" "vmm").surfaceBody = StageSources.originalStages[6]! := rfl

theorem next_source_exact :
    (source "r9" "vaddmm_1" "vmm_1").surfaceBody = StageSources.originalStages[9]! := rfl

private theorem dot_ready (rest : Algebra Carrier) (p : Option ComputeDType)
    (a : Values Carrier .bf16 [128,256]) (b : Values Carrier .bf16 [256,128]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (values
        (scalar (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest))
        .bf16 .bf16 [] a b) := dot_supported rest p a b

def execute (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) :
    {t : State Carrier // run (model rest) (source stem input output).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, dot_ready]
  rfl

theorem safe (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (readBound : 32768 ≤ bounds input) (writeBound : 16384 ≤ bounds output) :
    Safety.traceSafeList (model rest) bounds (source stem input output).surfaceBody s := by
  simp [source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, dot_ready,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i j
    have first := i.isLt
    have second := j.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) readBound
    | exact Nat.lt_of_lt_of_le (by omega) writeBound

def lhs (input : RegionName) (s : State Carrier) : Values Carrier .bf16 [128,256] :=
  fun i => (s.mem input (i.1.val * 256 + i.2.1.val)).read .bf16

def rhs (input : RegionName) (s : State Carrier) : Values Carrier .bf16 [256,128] :=
  fun i => (s.mem input (i.2.1.val * 256 + i.1.val)).read .bf16

def gram (rest : Algebra Carrier) (input : RegionName) (s : State Carrier) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest))
      .bf16 .bf16 [] (lhs input s) (rhs input s) i))

theorem gram_at (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (i j : Fin 128) :
    (execute rest stem input output s).val.mem output (i.val * 128 + j.val) = gram rest input s (i,j,PUnit.unit) := by
  have rowBound := i.isLt
  have colBound := j.isLt
  have inside : i.val * 128 + j.val < 128 * 128 := by omega
  have row : (i.val * 128 + j.val) / 128 = i.val := by omega
  have col : (i.val * 128 + j.val) % 128 = j.val := by omega
  have index : DenseTile.matrixIndex 128 128 (i.val * 128 + j.val) inside = (i,j,PUnit.unit) := by
    unfold DenseTile.matrixIndex
    exact Prod.ext (Fin.ext row) (Prod.ext (Fin.ext col) rfl)
  simp only [execute]
  rw [DenseTile.matrix_at_explicit 128 128 output _ _ _ inside, index]
  simp (disch := exact Fin.isLt _) only [gram, lhs, rhs, Nat.mod_eq_of_lt]
  try rfl

theorem frame (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ 16384 ≤ i) :
    (execute rest stem input output s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseTile.matrix_frame 128 128 output _ _ r i outside

#axiomsClean source_exact
#axiomsClean safe
#axiomsClean gram_at
#axiomsClean frame

end Parameterized

abbrev source := Parameterized.source "r6" "vdiv" "vmm"
abbrev execute (rest : Algebra Carrier) := Parameterized.execute rest "r6" "vdiv" "vmm"
abbrev safe (rest : Algebra Carrier) := Parameterized.safe rest "r6" "vdiv" "vmm"
abbrev frame (rest : Algebra Carrier) := Parameterized.frame rest "r6" "vdiv" "vmm"
abbrev lhs := Parameterized.lhs "vdiv"
abbrev rhs := Parameterized.rhs "vdiv"
abbrev gram (rest : Algebra Carrier) := Parameterized.gram rest "vdiv"
abbrev gram_at (rest : Algebra Carrier) := Parameterized.gram_at rest "r6" "vdiv" "vmm"

theorem source_exact : source.surfaceBody = StageSources.originalStages[6]! := Parameterized.source_exact
#axiomsClean source_exact

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram

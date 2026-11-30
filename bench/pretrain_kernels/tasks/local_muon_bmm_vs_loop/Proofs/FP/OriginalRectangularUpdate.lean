import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalRectangularUpdate.Parameterized

open VeriTile Triton FP FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier dot_supported word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange values

def source (stem : String) (vaddmm_ptr vdiv_ptr vaddmm_1_ptr : RegionName) : ComputeKernel :=
  muon_register_template [
    "r8_row" => stem ++ "_row", "r8_col" => stem ++ "_col", "r8_lane" => stem ++ "_lane",
    "r8_left" => stem ++ "_left", "r8_right" => stem ++ "_right", "r8_value" => stem ++ "_value"]
  (triton {
    r8_row = tl.arange($(128))
    r8_col = tl.arange($(256))
    r8_lane = tl.arange($(128))
    r8_left = tl.load($(vaddmm_ptr) + (((r8_row[:, None] % $(128)) * $(128)) + (r8_lane[None, :] % $(128))), dtype=tl.bfloat16)
    r8_right = tl.load($(vdiv_ptr) + (((r8_lane[:, None] % $(128)) * $(256)) + (r8_col[None, :] % $(256))), dtype=tl.bfloat16)
    r8_value = tl.dot(r8_left, r8_right)
    r8_value = r8_value + tl.load($(vdiv_ptr) + (((r8_row[:, None] % $(128)) * $(256)) + (r8_col[None, :] % $(256))), dtype=tl.bfloat16) * 3.4445
    r8_value = r8_value.to(tl.bfloat16)
    tl.store($(vaddmm_1_ptr) + ((r8_row[:, None] * $(256)) + r8_col[None, :]), r8_value)
  })

private theorem supported (rest : Algebra Carrier) (p : Option ComputeDType)
    (lhs : Values Carrier .bf16 [128,128]) (rhs : Values Carrier .bf16 [128,256]) :
    (OriginalGram.model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) lhs rhs =
      some (values (scalar (word rest)) .bf16 .bf16 [] lhs rhs) :=
  dot_supported rest p lhs rhs

def execute (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) :
    {t : State Carrier // run (OriginalGram.model rest) (source stem matrix update output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,State.scatter_regs,
    integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,supported]
  rfl

theorem safe (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (matrixBound : 16384 ≤ bounds matrix) (updateBound : 32768 ≤ bounds update)
    (outputBound : 32768 ≤ bounds output) :
    Safety.traceSafeList (OriginalGram.model rest) bounds (source stem matrix update output).surfaceBody s := by
  simp [source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,State.scatter_regs,
    integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,supported,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro i j
    have row := i.isLt
    have col := j.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) matrixBound
    | exact Nat.lt_of_lt_of_le (by omega) updateBound
    | exact Nat.lt_of_lt_of_le (by omega) outputBound

theorem frame (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ 32768 ≤ i) :
    (execute rest stem matrix update output s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseTile.matrix_frame 128 256 output _ _ r i outside

def affine (rest : Algebra Carrier) (dot residual : Carrier) : Carrier :=
  let M := OriginalGram.model rest
  let scaled := M.binary (some .fp32) .bf16 .mul residual (M.literal (some .fp32) .bf16 3.4445)
  M.cast none .fp32 .bf16 (M.binary none .fp32 .add dot (M.cast (some .fp32) .bf16 .fp32 scaled))

def square (matrix : RegionName) (s : State Carrier) : Values Carrier .bf16 [128,128] :=
  fun i => (s.mem matrix (i.1.val * 128 + i.2.1.val)).read .bf16

def rectangular (update : RegionName) (s : State Carrier) : Values Carrier .bf16 [128,256] :=
  fun i => (s.mem update (i.1.val * 256 + i.2.1.val)).read .bf16

def resultCell (rest : Algebra Carrier) (matrix update : RegionName) (s : State Carrier)
    (i : TileIndex [128,256]) : Cell Carrier :=
  Cell.mk .bf16 (affine rest
    (values (scalar (word rest)) .bf16 .bf16 [] (square matrix s) (rectangular update s) i)
    (rectangular update s i))

theorem result_at (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (i : Fin 128) (j : Fin 256) :
    (execute rest stem matrix update output s).val.mem output (i.val * 256 + j.val) =
      resultCell rest matrix update s (i,j,PUnit.unit) := by
  have rowBound := i.isLt
  have colBound := j.isLt
  have inside : i.val * 256 + j.val < 128 * 256 := by omega
  have row : (i.val * 256 + j.val) / 256 = i.val := by omega
  have col : (i.val * 256 + j.val) % 256 = j.val := by omega
  have index : DenseTile.matrixIndex 128 256 (i.val * 256 + j.val) inside = (i,j,PUnit.unit) := by
    unfold DenseTile.matrixIndex
    exact Prod.ext (Fin.ext row) (Prod.ext (Fin.ext col) rfl)
  simp only [execute]
  rw [DenseTile.matrix_at_explicit 128 256 output _ _ _ inside,index]
  simp (disch := exact Fin.isLt _) only [Nat.mod_eq_of_lt,resultCell,affine,square,rectangular]
  rfl

#axiomsClean execute
#axiomsClean safe
#axiomsClean frame
#axiomsClean result_at

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalRectangularUpdate.Parameterized

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalRectangularUpdate

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section

abbrev source := Parameterized.source "r8" "vaddmm" "vdiv" "vaddmm_1"
abbrev execute (rest : Algebra Carrier) := Parameterized.execute rest "r8" "vaddmm" "vdiv" "vaddmm_1"
abbrev safe (rest : Algebra Carrier) := Parameterized.safe rest "r8" "vaddmm" "vdiv" "vaddmm_1"
abbrev frame (rest : Algebra Carrier) := Parameterized.frame rest "r8" "vaddmm" "vdiv" "vaddmm_1"
abbrev affine := Parameterized.affine
abbrev square := Parameterized.square "vaddmm"
abbrev rectangular := Parameterized.rectangular "vdiv"
abbrev resultCell (rest : Algebra Carrier) := Parameterized.resultCell rest "vaddmm" "vdiv"
abbrev result_at (rest : Algebra Carrier) := Parameterized.result_at rest "r8" "vaddmm" "vdiv" "vaddmm_1"

theorem source_exact : source.surfaceBody = StageSources.originalStages[8]! := rfl

#axiomsClean source_exact

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalRectangularUpdate

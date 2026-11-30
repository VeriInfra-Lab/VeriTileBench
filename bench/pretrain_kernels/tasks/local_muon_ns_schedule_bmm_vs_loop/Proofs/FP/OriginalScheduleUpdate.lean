import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.PolynomialStageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalScheduleUpdate

open VeriTile Triton FP FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier dot_supported word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange values

open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open PolynomialStageSources (Coefficients)

private abbrev source (c : Coefficients) (stem : String) (matrix update output : RegionName) : ComputeKernel :=
  PolynomialStageSources.originalUpdate c stem matrix update output

private theorem supported (rest : Algebra Carrier) (p : Option ComputeDType)
    (lhs : Values Carrier .bf16 [128,128]) (rhs : Values Carrier .bf16 [128,256]) :
    (OriginalGram.model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) lhs rhs =
      some (values (scalar (word rest)) .bf16 .bf16 [] lhs rhs) :=
  dot_supported rest p lhs rhs

def execute (c : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) :
    {t : State Carrier // run (OriginalGram.model rest) (source c stem matrix update output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [source, PolynomialStageSources.originalUpdate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,State.scatter_regs,
    integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,supported]
  rfl

theorem safe (c : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (matrixBound : 16384 ≤ bounds matrix) (updateBound : 32768 ≤ bounds update)
    (outputBound : 32768 ≤ bounds output) :
    Safety.traceSafeList (OriginalGram.model rest) bounds (source c stem matrix update output).surfaceBody s := by
  simp [source, PolynomialStageSources.originalUpdate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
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

theorem frame (c : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ 32768 ≤ i) :
    (execute c rest stem matrix update output s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseTile.matrix_frame 128 256 output _ _ r i outside

def affine (c : Coefficients) (rest : Algebra Carrier) (dot residual : Carrier) : Carrier :=
  let M := OriginalGram.model rest
  let scaled := M.binary (some .fp32) .bf16 .mul residual (M.literal (some .fp32) .bf16 c.update)
  M.cast none .fp32 .bf16 (M.binary none .fp32 .add dot (M.cast (some .fp32) .bf16 .fp32 scaled))

def square (matrix : RegionName) (s : State Carrier) : Values Carrier .bf16 [128,128] :=
  fun i => (s.mem matrix (i.1.val * 128 + i.2.1.val)).read .bf16

def rectangular (update : RegionName) (s : State Carrier) : Values Carrier .bf16 [128,256] :=
  fun i => (s.mem update (i.1.val * 256 + i.2.1.val)).read .bf16

def resultCell (c : Coefficients) (rest : Algebra Carrier) (matrix update : RegionName) (s : State Carrier)
    (i : TileIndex [128,256]) : Cell Carrier :=
  Cell.mk .bf16 (affine c rest
    (values (scalar (word rest)) .bf16 .bf16 [] (square matrix s) (rectangular update s) i)
    (rectangular update s i))

theorem result_at (c : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (i : Fin 128) (j : Fin 256) :
    (execute c rest stem matrix update output s).val.mem output (i.val * 256 + j.val) =
      resultCell c rest matrix update s (i,j,PUnit.unit) := by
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
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalScheduleUpdate

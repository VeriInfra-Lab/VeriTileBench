import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalSquareAffine

open VeriTile Triton FP FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier dot_supported word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 16500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange values

namespace Parameterized

def source (stem : String) (vmm_ptr vaddmm_ptr : RegionName) : ComputeKernel :=
  muon_register_template [
    "r7_row" => stem ++ "_row", "r7_col" => stem ++ "_col", "r7_lane" => stem ++ "_lane",
    "r7_left" => stem ++ "_left", "r7_right" => stem ++ "_right", "r7_value" => stem ++ "_value"]
  (triton {
    r7_row = tl.arange($(128))
    r7_col = tl.arange($(128))
    r7_lane = tl.arange($(128))
    r7_left = tl.load($(vmm_ptr) + (((r7_row[:, None] % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.bfloat16)
    r7_right = tl.load($(vmm_ptr) + (((r7_lane[:, None] % $(128)) * $(128)) + (r7_col[None, :] % $(128))), dtype=tl.bfloat16)
    r7_value = tl.dot(r7_left, r7_right)
    r7_value = r7_value * 2.0315
    r7_value = r7_value + tl.load($(vmm_ptr) + (((r7_row[:, None] % $(128)) * $(128)) + (r7_col[None, :] % $(128))), dtype=tl.bfloat16) * -4.775
    r7_value = r7_value.to(tl.bfloat16)
    tl.store($(vaddmm_ptr) + ((r7_row[:, None] * $(128)) + r7_col[None, :]), r7_value)
  })

theorem source_exact :
    (source "r7" "vmm" "vaddmm").surfaceBody = StageSources.originalStages[7]! := rfl

theorem next_source_exact :
    (source "r10" "vmm_1" "vaddmm_2").surfaceBody = StageSources.originalStages[10]! := rfl

private theorem supported (rest : Algebra Carrier) (p : Option ComputeDType)
    (lhs rhs : Values Carrier .bf16 [128,128]) :
    (OriginalGram.model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) lhs rhs =
      some (values (scalar (word rest)) .bf16 .bf16 [] lhs rhs) :=
  dot_supported rest p lhs rhs

def execute (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) :
    {t : State Carrier // run (OriginalGram.model rest) (source stem input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,State.scatter_regs,
    integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,supported]
  rfl

theorem safe (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (readBound : 16384 ≤ bounds input) (writeBound : 16384 ≤ bounds output) :
    Safety.traceSafeList (OriginalGram.model rest) bounds (source stem input output).surfaceBody s := by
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
    | exact Nat.lt_of_lt_of_le (by omega) readBound
    | exact Nat.lt_of_lt_of_le (by omega) writeBound

theorem frame (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ 16384 ≤ i) :
    (execute rest stem input output s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseTile.matrix_frame 128 128 output _ _ r i outside

def affine (rest : Algebra Carrier) (square entry : Carrier) : Carrier :=
  let M := OriginalGram.model rest
  let scaledSquare := M.binary none .fp32 .mul square (M.literal none .fp32 2.0315)
  let scaledEntry :=
    M.binary (some .fp32) .bf16 .mul entry (M.literal (some .fp32) .bf16 (-4.775))
  M.cast none .fp32 .bf16
    (M.binary none .fp32 .add scaledSquare (M.cast (some .fp32) .bf16 .fp32 scaledEntry))

def block (input : RegionName) (s : State Carrier) : Values Carrier .bf16 [128,128] :=
  fun i => (s.mem input (i.1.val * 128 + i.2.1.val)).read .bf16

def resultCell (rest : Algebra Carrier) (input : RegionName) (s : State Carrier)
    (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (affine rest
    (values (scalar (word rest)) .bf16 .bf16 [] (block input s) (block input s) i) (block input s i))

theorem result_at (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (i j : Fin 128) :
    (execute rest stem input output s).val.mem output (i.val * 128 + j.val) =
      resultCell rest input s (i,j,PUnit.unit) := by
  have rowBound := i.isLt
  have colBound := j.isLt
  have inside : i.val * 128 + j.val < 128 * 128 := by omega
  have row : (i.val * 128 + j.val) / 128 = i.val := by omega
  have col : (i.val * 128 + j.val) % 128 = j.val := by omega
  have index : DenseTile.matrixIndex 128 128 (i.val * 128 + j.val) inside = (i,j,PUnit.unit) := by
    unfold DenseTile.matrixIndex
    exact Prod.ext (Fin.ext row) (Prod.ext (Fin.ext col) rfl)
  simp only [execute]
  rw [DenseTile.matrix_at_explicit 128 128 output _ _ _ inside,index]
  simp (disch := exact Fin.isLt _) only [Nat.mod_eq_of_lt,resultCell,affine,block]
  rfl

#axiomsClean source_exact
#axiomsClean execute
#axiomsClean safe
#axiomsClean frame
#axiomsClean result_at

end Parameterized

abbrev source := Parameterized.source "r7" "vmm" "vaddmm"
abbrev execute (rest : Algebra Carrier) := Parameterized.execute rest "r7" "vmm" "vaddmm"
abbrev safe (rest : Algebra Carrier) := Parameterized.safe rest "r7" "vmm" "vaddmm"
abbrev frame (rest : Algebra Carrier) := Parameterized.frame rest "r7" "vmm" "vaddmm"
abbrev block := Parameterized.block "vmm"
abbrev affine := Parameterized.affine
abbrev resultCell (rest : Algebra Carrier) := Parameterized.resultCell rest "vmm"
abbrev result_at (rest : Algebra Carrier) := Parameterized.result_at rest "r7" "vmm" "vaddmm"

theorem source_exact : source.surfaceBody = StageSources.originalStages[7]! := Parameterized.source_exact
#axiomsClean source_exact

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalSquareAffine

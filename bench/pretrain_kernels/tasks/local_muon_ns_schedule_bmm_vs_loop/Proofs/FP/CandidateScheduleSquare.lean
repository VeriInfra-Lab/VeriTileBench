import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateSquareAffineSource
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.OriginalScheduleSquare
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MatrixAxes
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateScheduleSquare

open VeriTile Triton FP FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph
  (Carrier block_at block_frame dot_supported word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16500000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2300
attribute [local irreducible] TileShape.allIndices List.finRange values

open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open PolynomialStageSources (Coefficients)

private abbrev source (coeff : Coefficients) (stem : String) (input output : RegionName) : ComputeKernel :=
  PolynomialStageSources.candidateSquare coeff stem input output

def indices (coeff : Coefficients) (stem : String) (input output : RegionName) := (source coeff stem input output).surfaceBody.take 3

def groupBody (coeff : Coefficients) (stem : String) (input output : RegionName) : List ComputeStmt :=
  match (source coeff stem input output).surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

theorem group_loop (coeff : Coefficients) (stem : String) (input output : RegionName) :
    (source coeff stem input output).surfaceBody =
      indices coeff stem input output ++ [.forRangeDyn (stem ++ "_group") (.constNat 0) (.constNat 4)
        (.constNat 1) (groupBody coeff stem input output)] := rfl

private abbrev Indexed (stem : String) (s : State Carrier) := MatrixAxes.Ready stem 128 128 128 s

private theorem indices_exact (coeff : Coefficients) (stem : String) (input output : RegionName) :
    indices coeff stem input output = (MatrixAxes.source stem 128 128 128).surfaceBody := rfl

private theorem supported_dot (rest : Algebra Carrier) (precision : Option ComputeDType)
    (lhs : Values Carrier .bf16 [128,128]) (rhs : Values Carrier .bf16 [128,128]) :
    (OriginalGram.model rest).dotTyped precision .bf16 .bf16 .fp32 {} (batch := []) lhs rhs =
      some (values (scalar (word rest)) .bf16 .bf16 [] lhs rhs) :=
  dot_supported rest precision lhs rhs

def block (input : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [128,128] :=
  fun i => (s.mem input (g.val * 16384 + i.1.val * 128 + i.2.1.val)).read .bf16

def leftCode (coeff : Coefficients) (stem : String) (input output : RegionName) := (groupBody coeff stem input output).take 1

def rightCode (coeff : Coefficients) (stem : String) (input output : RegionName) := ((groupBody coeff stem input output).drop 1).take 1

def resultCode (coeff : Coefficients) (stem : String) (input output : RegionName) := (groupBody coeff stem input output).drop 2

private theorem group_parts (coeff : Coefficients) (stem : String) (input output : RegionName) :
    groupBody coeff stem input output =
      leftCode coeff stem input output ++ (rightCode coeff stem input output ++ resultCode coeff stem input output) := rfl

def withLeft (stem : String) (input : RegionName) (s : State Carrier) (g : Fin 4) : State Carrier :=
  s.setReg (stem ++ "_left") .bf16 [128,128] (block input s g)

def withRight (stem : String) (input : RegionName) (s : State Carrier) (g : Fin 4) : State Carrier :=
  (withLeft stem input s g).setReg (stem ++ "_right") .bf16 [128,128] (block input s g)

private def loadedBlock (input : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [128,128] :=
  fun i =>
    let a := g.val % 4 * 16384 + i.1.val * 128 + i.2.1.val
    (s.mem input (a / 16384 % 4 * 16384 + a / 128 % 128 * 128 + a % 128)).read .bf16

private theorem loaded (input : RegionName) (s : State Carrier) (g : Fin 4) : loadedBlock input s g = block input s g := by
  funext i
  exact congrArg (fun off => (s.mem input off).read .bf16) (CandidateSquareAffine.matrix_layout g i.1 i.2.1)

private theorem load_left (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    run (OriginalGram.model rest) (leftCode coeff stem input output) s =
      some (s.setReg (stem ++ "_left") .bf16 [128,128] (loadedBlock input s g)) := by
  simp [leftCode,groupBody,source, PolynomialStageSources.candidateSquare,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,TileShape.axisDim,loadedBlock]
  try rfl

private theorem load_right (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    run (OriginalGram.model rest) (rightCode coeff stem input output) (withLeft stem input s g) =
      some ((withLeft stem input s g).setReg (stem ++ "_right") .bf16 [128,128] (loadedBlock input s g)) := by
  simp [rightCode,groupBody,source, PolynomialStageSources.candidateSquare,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,TileShape.axisDim,withLeft,loadedBlock]
  try rfl

theorem left_trace (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 65536 ≤ bounds input) :
    Trace (OriginalGram.model rest) bounds (leftCode coeff stem input output) s (withLeft stem input s g) := by
  have addresses (row : Fin 128) (lane : Fin 128) := CandidateSquareAffine.matrix_layout g row lane
  constructor
  · exact (load_left coeff rest stem input output s g ready group).trans
      (congrArg (fun x : Values Carrier .bf16 [128,128] => some (s.setReg (stem ++ "_left") .bf16 [128,128] x))
        (loaded input s g))
  · simp [leftCode,groupBody,source, PolynomialStageSources.candidateSquare,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
      bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,Option.bind,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,
      Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
      Safety.addressSafe,Safety.maskActive,addresses]
    intro row lane
    have hg := g.isLt
    have hr := row.isLt
    have hl := lane.isLt
    exact Nat.lt_of_lt_of_le (by omega) inputBound

theorem right_trace (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 65536 ≤ bounds input) :
    Trace (OriginalGram.model rest) bounds (rightCode coeff stem input output) (withLeft stem input s g) (withRight stem input s g) := by
  have addresses (lane : Fin 128) (col : Fin 128) := CandidateSquareAffine.matrix_layout g lane col
  constructor
  · exact (load_right coeff rest stem input output s g ready group).trans
      (congrArg (fun x : Values Carrier .bf16 [128,128] => some ((withLeft stem input s g).setReg (stem ++ "_right") .bf16 [128,128] x))
        (loaded input s g))
  · simp [rightCode,groupBody,source, PolynomialStageSources.candidateSquare,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
      bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,Option.bind,TileShape.axisDim,withLeft,Safety.traceSafeList,Safety.stepSafe,
      Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
      Safety.addressSafe,Safety.maskActive,addresses]
    intro lane col
    have hg := g.isLt
    have hl := lane.isLt
    have hc := col.isLt
    exact Nat.lt_of_lt_of_le (by omega) inputBound

def executeResult (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    {t : State Carrier // run (OriginalGram.model rest) (resultCode coeff stem input output) (withRight stem input s g) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [resultCode,groupBody,source, PolynomialStageSources.candidateSquare,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,Option.map,TileShape.axisDim,withLeft,withRight,
    State.scatter_regs,supported_dot,ofFloat,toFloat]
  rfl

theorem result_safe (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 65536 ≤ bounds input)
    (outputBound : 65536 ≤ bounds output) :
    Safety.traceSafeList (OriginalGram.model rest) bounds (resultCode coeff stem input output) (withRight stem input s g) := by
  have addresses (row col : Fin 128) := CandidateSquareAffine.matrix_layout g row col
  simp [resultCode,groupBody,source, PolynomialStageSources.candidateSquare,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,Option.map,TileShape.axisDim,withLeft,withRight,
    State.scatter_regs,supported_dot,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,addresses]
  constructor
  all_goals
    intro row col
    have hg := g.isLt
    have hr := row.isLt
    have hc := col.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) inputBound
    | exact Nat.lt_of_lt_of_le (by omega) outputBound

theorem group_trace (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 65536 ≤ bounds input)
    (outputBound : 65536 ≤ bounds output) :
    Trace (OriginalGram.model rest) bounds (groupBody coeff stem input output) s (executeResult coeff rest stem input output s g ready group).val := by
  rw [group_parts]
  exact (left_trace coeff rest stem input output s g ready group bounds inputBound).concat
    ((right_trace coeff rest stem input output s g ready group bounds inputBound).concat
      ⟨(executeResult coeff rest stem input output s g ready group).property, result_safe coeff rest stem input output s g ready group bounds inputBound outputBound⟩)

def resultCell (coeff : Coefficients) (rest : Algebra Carrier) (input : RegionName) (s : State Carrier) (g : Fin 4)
    (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (OriginalScheduleSquare.affine coeff rest
    (values (scalar (word rest)) .bf16 .bf16 [] (block input s g) (block input s g) i) (block input s g i))

theorem result_indices (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    Indexed stem (executeResult coeff rest stem input output s g ready group).val := by
  constructor <;> simp [executeResult,State.scatter_regs,withRight,withLeft,State.setReg,
    ready.row,ready.col,ready.lane]

theorem result_frame (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ i < g.val * 16384 ∨ g.val * 16384 + 16384 ≤ i) :
    (executeResult coeff rest stem input output s g ready group).val.mem r i = s.mem r i := by
  simp only [executeResult]
  exact block_frame 128 128 (g.val * 16384) output _ _ r i outside

theorem result_at (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (i j : Fin 128) :
    (executeResult coeff rest stem input output s g ready group).val.mem output
      (g.val * 16384 + (i.val * 128 + j.val)) = resultCell coeff rest input s g (i,j,PUnit.unit) := by
  have rowBound := i.isLt
  have colBound := j.isLt
  have inside : i.val * 128 + j.val < 128 * 128 := by omega
  have row : (i.val * 128 + j.val) / 128 = i.val := by omega
  have col : (i.val * 128 + j.val) % 128 = j.val := by omega
  have index : DenseTile.matrixIndex 128 128 (i.val * 128 + j.val) inside = (i,j,PUnit.unit) := by
    unfold DenseTile.matrixIndex
    exact Prod.ext (Fin.ext row) (Prod.ext (Fin.ext col) rfl)
  simp only [executeResult]
  rw [block_at 128 128 (g.val * 16384) output _ _ ⟨_,inside⟩,index]
  simp only [resultCell, OriginalScheduleSquare.affine,
    block, CandidateSquareAffine.matrix_layout g i j]

#axiomsClean indices_exact
#axiomsClean group_trace
#axiomsClean result_indices
#axiomsClean result_frame
#axiomsClean result_at


attribute [local irreducible] executeResult groupBody

private theorem sameInput (coeff : Coefficients) (rest : Algebra Carrier) (input : RegionName) (s t : State Carrier) (g : Fin 4)
    (retainedInput : ∀ i, t.mem input i = s.mem input i)
    (i : TileIndex [128,128]) :
    resultCell coeff rest input t g i = resultCell coeff rest input s g i := by
  have blocks : block input t g = block input s g := by
    funext j
    exact congrArg (fun cell => cell.read .bf16) (retainedInput _)
  simp only [resultCell,blocks]

theorem run_all (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (input output : RegionName) (bounds : RegionName → Nat)
    (readBound : 65536 ≤ bounds input)
    (writeBound : 65536 ≤ bounds output) (inputNe : input ≠ output) (s : State Carrier) :
    ∃ t, Trace (OriginalGram.model rest) bounds (source coeff stem input output).surfaceBody s t ∧
      (∀ (g : Fin 4) (i j : Fin 128),
        t.mem output (g.val * 16384 + (i.val * 128 + j.val)) =
          resultCell coeff rest input s g (i,j,PUnit.unit)) ∧
      (∀ (r : RegionName) i, (r ≠ output ∨ 65536 ≤ i) → t.mem r i = s.mem r i) := by
  let model := OriginalGram.model rest
  let seed := MatrixAxes.withAxes stem 128 128 128 s
  let invariant (t : State Carrier) : Prop :=
    Indexed stem t ∧ ∀ i, t.mem input i = s.mem input i
  let groupOf (g : Nat) : Fin 4 := ⟨g % 4, Nat.mod_lt g (by decide)⟩
  let expected (g : Nat) (i : TileIndex [128,128]) := resultCell coeff rest input s (groupOf g) i
  have stepper (cur : Nat) (t : State Carrier) (inside : cur < 4) (ready : invariant t) :
      ∃ u, run model (groupBody coeff stem input output) (t.setReg (stem ++ "_group") .nat [] (fun _ => cur)) = some u ∧
        Safety.traceSafeList model bounds (groupBody coeff stem input output) (t.setReg (stem ++ "_group") .nat [] (fun _ => cur)) ∧
        invariant u ∧ GroupFrame output cur (cur + 1) t u ∧
        ∀ i, u.mem output (dotOffset cur i) = expected cur i := by
    let g : Fin 4 := ⟨cur, inside⟩
    let active := MatrixAxes.withGroup stem cur t
    have regs := MatrixAxes.group_ready stem cur 128 128 128 t ready.1
    have group := MatrixAxes.group_reg stem cur t
    let next := (executeResult coeff rest stem input output active g regs group).val
    have trace := group_trace coeff rest stem input output active g regs group bounds readBound writeBound
    have frame : GroupFrame output cur (cur + 1) t next := by
      intro r i outside
      have reduced : r ≠ output ∨
          i < g.val * 16384 ∨ g.val * 16384 + 16384 ≤ i := by
        simpa only [OutsideGroups,Nat.add_mul,Nat.one_mul] using outside
      exact result_frame coeff rest stem input output active g regs group r i reduced
    have unchanged (i : Nat) : active.mem input i = s.mem input i := ready.2 i
    have retained : invariant next :=
      ⟨result_indices coeff rest stem input output active g regs group, fun i =>
        (frame input i (Or.inl inputNe)).trans (ready.2 i)⟩
    refine ⟨next,trace.1,trace.2,retained,frame,?_⟩
    rintro ⟨i,j,⟨⟩⟩
    have groupEq : g = groupOf cur := Fin.ext (Nat.mod_eq_of_lt inside).symm
    calc
      _ = resultCell coeff rest input active g (i,j,PUnit.unit) := by
        simpa only [dotOffset,Nat.add_assoc] using result_at coeff rest stem input output active g regs group i j
      _ = resultCell coeff rest input s g (i,j,PUnit.unit) := sameInput coeff rest input s active g unchanged _
      _ = _ := congrArg (fun k => resultCell coeff rest input s k (i,j,PUnit.unit)) groupEq
  have initial : invariant seed := ⟨MatrixAxes.axes_ready stem 128 128 128 s,fun _ => rfl⟩
  obtain ⟨t,ran,safe,_,frame,word⟩ := group_range model bounds (stem ++ "_group") (groupBody coeff stem input output) 4
    output expected invariant stepper 0 (by decide) seed initial
  have head : Trace model bounds (indices coeff stem input output) s seed := by
    rw [indices_exact]
    exact MatrixAxes.axes_trace model bounds stem 128 128 128 s
  have all : Trace model bounds (source coeff stem input output).surfaceBody s t := by
    rw [group_loop]
    exact head.concat (Trace.rangeStmt ran safe)
  refine ⟨t,all,?_,?_⟩
  · intro g i j
    have found := word g.val (Nat.zero_le _) g.isLt (i,j,PUnit.unit)
    have groupEq : groupOf g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
    have expectedWord : expected g.val (i,j,PUnit.unit) = resultCell coeff rest input s g (i,j,PUnit.unit) :=
      congrArg (fun group => resultCell coeff rest input s group (i,j,PUnit.unit)) groupEq
    simpa only [dotOffset,Nat.add_assoc] using found.trans expectedWord
  · intro r i outside
    exact frame r i (outside.imp_right Or.inr)

#axiomsClean run_all

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateScheduleSquare

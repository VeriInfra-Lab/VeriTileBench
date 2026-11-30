import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.OriginalScheduleUpdate
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.BlockRange

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateScheduleUpdate

open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph
  (Carrier block_at block_frame dot_supported word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange values

open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open PolynomialStageSources (Coefficients)

private abbrev source (coeff : Coefficients) (stem : String) (matrix update output : RegionName) : ComputeKernel :=
  PolynomialStageSources.candidateUpdate coeff stem matrix update output

def indices (coeff : Coefficients) (stem : String) (matrix update output : RegionName) :=
  (source coeff stem matrix update output).surfaceBody.take 3

def groupBody (coeff : Coefficients) (stem : String) (matrix update output : RegionName) : List ComputeStmt :=
  match (source coeff stem matrix update output).surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

theorem group_loop (coeff : Coefficients) (stem : String) (matrix update output : RegionName) :
    (source coeff stem matrix update output).surfaceBody =
      indices coeff stem matrix update output ++ [.forRangeDyn (stem ++ "_group") (.constNat 0) (.constNat 4) (.constNat 1) (groupBody coeff stem matrix update output)] := rfl

def withIndices (stem : String) (s : State Carrier) : State Carrier :=
  ((s.setReg (stem ++ "_row") .nat [128] (fun i => i.1.val)).setReg
    (stem ++ "_col") .nat [256] (fun i => i.1.val)).setReg
      (stem ++ "_lane") .nat [128] (fun i => i.1.val)

structure Indexed (stem : String) (s : State Carrier) : Prop where
  row : s.regs .nat [128] (stem ++ "_row") = some (fun i => i.1.val)
  col : s.regs .nat [256] (stem ++ "_col") = some (fun i => i.1.val)
  lane : s.regs .nat [128] (stem ++ "_lane") = some (fun i => i.1.val)

theorem indices_ready (stem : String) (s : State Carrier) : Indexed stem (withIndices stem s) := by
  constructor <;> simp [withIndices, State.setReg]

theorem indices_trace (coeff : Coefficients) (stem : String) (matrix update output : RegionName) (M : Algebra Carrier) (b : RegionName → Nat)
    (s : State Carrier) : Trace M b (indices coeff stem matrix update output) s (withIndices stem s) := by
  constructor
  · simp [indices,source, PolynomialStageSources.candidateUpdate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,State.setReg,withIndices,Option.bind]
  · simp [indices,source, PolynomialStageSources.candidateUpdate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
      Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind]

private theorem supported (rest : Algebra Carrier) (p : Option ComputeDType)
    (lhs : Values Carrier .bf16 [128,128]) (rhs : Values Carrier .bf16 [128,256]) :
    (OriginalGram.model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) lhs rhs =
      some (values (scalar (word rest)) .bf16 .bf16 [] lhs rhs) :=
  dot_supported rest p lhs rhs

def groupInput (stem : String) (s : State Carrier) (g : Nat) : State Carrier :=
  s.setReg (stem ++ "_group") .nat [] (fun _ => g)

theorem group_indices (stem : String) (s : State Carrier) (g : Nat) (ready : Indexed stem s) :
    Indexed stem (groupInput stem s g) := by
  constructor <;> simp [groupInput,State.setReg,ready.row,ready.col,ready.lane]

theorem group_reg (stem : String) (s : State Carrier) (g : Nat) :
    (groupInput stem s g).regs .nat [] (stem ++ "_group") = some (fun _ => g) := by
  simp [groupInput,State.setReg]

def execute (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    {t : State Carrier // run (OriginalGram.model rest) (groupBody coeff stem matrix update output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [groupBody,source, PolynomialStageSources.candidateUpdate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,Option.map,TileShape.axisDim,State.scatter_regs,
    supported,ofFloat,toFloat,Function.comp_apply]
  rfl

theorem safe (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (matrixBound : 65536 ≤ bounds matrix)
    (updateBound : 131072 ≤ bounds update) (outputBound : 131072 ≤ bounds output) :
    Safety.traceSafeList (OriginalGram.model rest) bounds (groupBody coeff stem matrix update output) s := by
  simp [groupBody,source, PolynomialStageSources.candidateUpdate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,Option.map,TileShape.axisDim,State.scatter_regs,
    supported,ofFloat,toFloat,Function.comp_apply,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro row col
    have hGroup := g.isLt
    have hRow := row.isLt
    have hCol := col.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) matrixBound
    | exact Nat.lt_of_lt_of_le (by omega) updateBound
    | exact Nat.lt_of_lt_of_le (by omega) outputBound

def square (matrix : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [128,128] :=
  fun i => (s.mem matrix (g.val * 16384 + i.1.val * 128 + i.2.1.val)).read .bf16

def rectangular (update : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [128,256] :=
  fun i => (s.mem update (g.val * 32768 + i.1.val * 256 + i.2.1.val)).read .bf16

def resultCell (coeff : Coefficients) (rest : Algebra Carrier) (matrix update : RegionName) (s : State Carrier) (g : Fin 4)
    (i : TileIndex [128,256]) : Cell Carrier :=
  Cell.mk .bf16 (OriginalScheduleUpdate.affine coeff rest
    (values (scalar (word rest)) .bf16 .bf16 [] (square matrix s g) (rectangular update s g) i) (rectangular update s g i))

theorem result_indices (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    Indexed stem (execute coeff rest stem matrix update output s g ready group).val := by
  constructor <;> simp [execute,State.scatter_regs,State.setReg,ready.row,ready.col,ready.lane]

theorem result_frame (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ i < g.val * 32768 ∨ g.val * 32768 + 32768 ≤ i) :
    (execute coeff rest stem matrix update output s g ready group).val.mem r i = s.mem r i := by
  simp only [execute]
  exact block_frame 128 256 (g.val * 32768) output _ _ r i outside

theorem result_at (coeff : Coefficients) (rest : Algebra Carrier) (stem : String) (matrix update output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (i : Fin 32768) :
    (execute coeff rest stem matrix update output s g ready group).val.mem output
      (g.val * 32768 + i.val) = resultCell coeff rest matrix update s g (DenseTile.matrixIndex 128 256 i.val i.isLt) := by
  have hGroup := g.isLt
  simp only [execute]
  rw [block_at 128 256 (g.val * 32768) output _ _ i]
  simp (disch := exact Fin.isLt _) only
    [Nat.mod_eq_of_lt,resultCell, OriginalScheduleUpdate.affine, square, rectangular]
  rfl

#axiomsClean group_loop
#axiomsClean indices_trace
#axiomsClean execute
#axiomsClean safe
#axiomsClean result_indices
#axiomsClean result_frame
#axiomsClean result_at

attribute [local irreducible] execute groupBody

private theorem sameInputs (coeff : Coefficients) (rest : Algebra Carrier) (matrix update : RegionName) (s t : State Carrier) (g : Fin 4)
    (sameMatrix : ∀ i, t.mem matrix i = s.mem matrix i)
    (sameUpdate : ∀ i, t.mem update i = s.mem update i)
    (i : TileIndex [128,256]) :
    resultCell coeff rest matrix update t g i = resultCell coeff rest matrix update s g i := by
  have sameSquare : square matrix t g = square matrix s g := by
    funext j
    exact congrArg (fun c => c.read .bf16) (sameMatrix _)
  have sameRect : rectangular update t g = rectangular update s g := by
    funext j
    exact congrArg (fun c => c.read .bf16) (sameUpdate _)
  simp only [resultCell,sameSquare,sameRect]

theorem run_all (coeff : Coefficients) (rest : Algebra Carrier) (stem : String)
    (matrix update output : RegionName) (bounds : RegionName → Nat)
    (matrixBound : 65536 ≤ bounds matrix) (updateBound : 131072 ≤ bounds update)
    (outputBound : 131072 ≤ bounds output) (matrixNe : matrix ≠ output)
    (updateNe : update ≠ output) (s : State Carrier) :
    ∃ t, Trace (OriginalGram.model rest) bounds (source coeff stem matrix update output).surfaceBody s t ∧
      (∀ (g : Fin 4) (i : Fin 32768),
        t.mem output (g.val * 32768 + i.val) =
          resultCell coeff rest matrix update s g (DenseTile.matrixIndex 128 256 i.val i.isLt)) ∧
      (∀ (r : RegionName) i, r ≠ output ∨ 131072 ≤ i → t.mem r i = s.mem r i) := by
  let model := OriginalGram.model rest
  let seed := withIndices stem s
  let invariant (t : State Carrier) : Prop :=
    Indexed stem t ∧
    (∀ i, t.mem matrix i = s.mem matrix i) ∧
    (∀ i, t.mem update i = s.mem update i)
  let groupOf (g : Nat) : Fin 4 := ⟨g % 4, Nat.mod_lt g (by decide)⟩
  let expected (g : Nat) (i : Fin 32768) : Cell Carrier :=
    resultCell coeff rest matrix update s (groupOf g) (DenseTile.matrixIndex 128 256 i.val i.isLt)
  have stepper (cur : Nat) (t : State Carrier) (inside : cur < 4) (ready : invariant t) :
      ∃ u, FP.Structural.run model (groupBody coeff stem matrix update output) (t.setReg (stem ++ "_group") .nat [] (fun _ => cur)) = some u ∧
        Safety.traceSafeList model bounds (groupBody coeff stem matrix update output) (t.setReg (stem ++ "_group") .nat [] (fun _ => cur)) ∧
        invariant u ∧ BlockRange.Frame output 32768 cur (cur+1) t u ∧
        ∀ (i : Fin 32768), u.mem output (cur * 32768 + i.val) = expected cur i := by
    let g : Fin 4 := ⟨cur, inside⟩
    let active := groupInput stem t cur
    have regs := group_indices stem t cur ready.1
    have group := group_reg stem t cur
    let next := execute coeff rest stem matrix update output active g regs group
    have frame : BlockRange.Frame output 32768 cur (cur+1) t next.val := by
      intro r i outside
      have h : r ≠ output ∨
          i < g.val * 32768 ∨ g.val * 32768 + 32768 ≤ i := by
        simpa only [BlockRange.Outside,Nat.add_mul,Nat.one_mul] using outside
      exact result_frame coeff rest stem matrix update output active g regs group r i h
    have retained : invariant next.val := by
      refine ⟨result_indices coeff rest stem matrix update output active g regs group, ?_, ?_⟩
      · intro i
        exact (frame matrix i (Or.inl matrixNe)).trans (ready.2.1 i)
      · intro i
        exact (frame update i (Or.inl updateNe)).trans (ready.2.2 i)
    refine ⟨next.val,next.property,safe coeff rest stem matrix update output active g regs group bounds matrixBound updateBound outputBound,retained,frame,?_⟩
    intro i
    have groupEq : g = groupOf cur := Fin.ext (Nat.mod_eq_of_lt inside).symm
    calc
      _ = resultCell coeff rest matrix update active g (DenseTile.matrixIndex 128 256 i.val i.isLt) :=
        result_at coeff rest stem matrix update output active g regs group i
      _ = resultCell coeff rest matrix update s g (DenseTile.matrixIndex 128 256 i.val i.isLt) :=
        sameInputs coeff rest matrix update s active g ready.2.1 ready.2.2 _
      _ = _ := congrArg (fun k => resultCell coeff rest matrix update s k (DenseTile.matrixIndex 128 256 i.val i.isLt)) groupEq
  have initial : invariant seed := ⟨indices_ready stem s,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨t,ran,safe,_,frame,words⟩ :=
    BlockRange.run model bounds (stem ++ "_group") (groupBody coeff stem matrix update output) output
      32768 4 expected invariant stepper 0 (by decide) seed initial
  have head : Trace model bounds (indices coeff stem matrix update output) s seed := indices_trace coeff stem matrix update output model bounds s
  have all : Trace model bounds (source coeff stem matrix update output).surfaceBody s t := by
    rw [group_loop]
    exact head.concat (Trace.rangeStmt ran safe)
  refine ⟨t,all,?_,?_⟩
  · intro g i
    have sameGroup : groupOf g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
    simpa only [expected,sameGroup] using words g.val (Nat.zero_le _) g.isLt i
  · intro r i outside
    exact frame r i (outside.imp_right Or.inr)

#axiomsClean run_all

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateScheduleUpdate

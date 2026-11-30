import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateGramSource
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MatrixAxes
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateGram.Parameterized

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

def source (stem : String) (candidate_vdiv_ptr candidate_vbmm_ptr : RegionName) : ComputeKernel :=
  muon_register_template [
    "r5_row" => stem ++ "_row", "r5_col" => stem ++ "_col", "r5_lane" => stem ++ "_lane",
    "r5_left" => stem ++ "_left", "r5_right" => stem ++ "_right", "r5_value" => stem ++ "_value",
    "r5_group" => stem ++ "_group"]
  (triton {
    r5_row = tl.arange($(128))
    r5_col = tl.arange($(128))
    r5_lane = tl.arange($(256))
    for r5_group in range($(4)) {
      r5_left = tl.load($(candidate_vdiv_ptr) + (((((((r5_group % $(4)) * $(32768)) + (r5_row[:, None] * $(256)) + r5_lane[None, :]) / $(32768)) % $(4)) * $(32768)) + ((((((r5_group % $(4)) * $(32768)) + (r5_row[:, None] * $(256)) + r5_lane[None, :]) / $(256)) % $(128)) * $(256)) + ((((r5_group % $(4)) * $(32768)) + (r5_row[:, None] * $(256)) + r5_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r5_right = tl.load($(candidate_vdiv_ptr) + (((((((r5_group % $(4)) * $(32768)) + (r5_lane[:, None] * $(128)) + r5_col[None, :]) / $(32768)) % $(4)) * $(32768)) + (((((r5_group % $(4)) * $(32768)) + (r5_lane[:, None] * $(128)) + r5_col[None, :]) % $(128)) * $(256)) + (((((r5_group % $(4)) * $(32768)) + (r5_lane[:, None] * $(128)) + r5_col[None, :]) / $(128)) % $(256))), dtype=tl.bfloat16)
      r5_value = tl.dot(r5_left, r5_right)
      r5_value = r5_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_ptr) + ((r5_group * $(16384)) + (r5_row[:, None] * $(128)) + r5_col[None, :]), r5_value)
    }
  })

theorem source_exact :
    (source "r5" "candidate_vdiv" "candidate_vbmm").surfaceBody = StageSources.candidateStages[5]! := rfl

theorem next_source_exact :
    (source "r8" "candidate_vbaddbmm_1" "candidate_vbmm_1").surfaceBody = StageSources.candidateStages[8]! := rfl

def indices (stem : String) (input output : RegionName) := (source stem input output).surfaceBody.take 3

def groupBody (stem : String) (input output : RegionName) : List ComputeStmt :=
  match (source stem input output).surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

theorem group_loop (stem : String) (input output : RegionName) :
    (source stem input output).surfaceBody =
      indices stem input output ++ [.forRangeDyn (stem ++ "_group") (.constNat 0) (.constNat 4)
        (.constNat 1) (groupBody stem input output)] := rfl

private abbrev Indexed (stem : String) (s : State Carrier) := MatrixAxes.Ready stem 128 128 256 s

private theorem indices_exact (stem : String) (input output : RegionName) :
    indices stem input output = (MatrixAxes.source stem 128 128 256).surfaceBody := rfl

private theorem supported_dot (rest : Algebra Carrier) (precision : Option ComputeDType)
    (lhs : Values Carrier .bf16 [128,256]) (rhs : Values Carrier .bf16 [256,128]) :
    (OriginalGram.model rest).dotTyped precision .bf16 .bf16 .fp32 {} (batch := []) lhs rhs =
      some (values (scalar (word rest)) .bf16 .bf16 [] lhs rhs) :=
  dot_supported rest precision lhs rhs

def lhsBlock (input : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [128,256] :=
  fun i => (s.mem input (g.val * 32768 + i.1.val * 256 + i.2.1.val)).read .bf16

def rhsBlock (input : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [256,128] :=
  fun i => (s.mem input (g.val * 32768 + i.2.1.val * 256 + i.1.val)).read .bf16

def gramBlock (rest : Algebra Carrier) (input : RegionName) (s : State Carrier) (g : Fin 4)
    (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 ((OriginalGram.model rest).cast none .fp32 .bf16
    (values (scalar (word rest)) .bf16 .bf16 [] (lhsBlock input s g) (rhsBlock input s g) i))

def leftCode (stem : String) (input output : RegionName) := (groupBody stem input output).take 1

def rightCode (stem : String) (input output : RegionName) := ((groupBody stem input output).drop 1).take 1

def resultCode (stem : String) (input output : RegionName) := (groupBody stem input output).drop 2

private theorem group_parts (stem : String) (input output : RegionName) :
    groupBody stem input output =
      leftCode stem input output ++ (rightCode stem input output ++ resultCode stem input output) := rfl

def withLeft (stem : String) (input : RegionName) (s : State Carrier) (g : Fin 4) : State Carrier :=
  s.setReg (stem ++ "_left") .bf16 [128,256] (lhsBlock input s g)

def withRight (stem : String) (input : RegionName) (s : State Carrier) (g : Fin 4) : State Carrier :=
  (withLeft stem input s g).setReg (stem ++ "_right") .bf16 [256,128] (rhsBlock input s g)

private def leftLoaded (input : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [128,256] :=
  fun i =>
    let a := g.val % 4 * 32768 + i.1.val * 256 + i.2.1.val
    (s.mem input (a / 32768 % 4 * 32768 + a / 256 % 128 * 256 + a % 256)).read .bf16

private def rightLoaded (input : RegionName) (s : State Carrier) (g : Fin 4) : Values Carrier .bf16 [256,128] :=
  fun i =>
    let a := g.val % 4 * 32768 + i.1.val * 128 + i.2.1.val
    (s.mem input (a / 32768 % 4 * 32768 + a % 128 * 256 + a / 128 % 256)).read .bf16

private theorem loaded_left (input : RegionName) (s : State Carrier) (g : Fin 4) : leftLoaded input s g = lhsBlock input s g := by
  funext i
  exact congrArg (fun off => (s.mem input off).read .bf16) (CandidateGram.left_layout g i.1 i.2.1)

private theorem loaded_right (input : RegionName) (s : State Carrier) (g : Fin 4) : rightLoaded input s g = rhsBlock input s g := by
  funext i
  exact congrArg (fun off => (s.mem input off).read .bf16) (CandidateGram.right_layout g i.1 i.2.1)

private theorem load_left (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    run (OriginalGram.model rest) (leftCode stem input output) s =
      some (s.setReg (stem ++ "_left") .bf16 [128,256] (leftLoaded input s g)) := by
  simp [leftCode,groupBody,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,TileShape.axisDim,leftLoaded]
  try rfl

private theorem load_right (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val)) :
    run (OriginalGram.model rest) (rightCode stem input output) (withLeft stem input s g) =
      some ((withLeft stem input s g).setReg (stem ++ "_right") .bf16 [256,128] (rightLoaded input s g)) := by
  simp [rightCode,groupBody,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,Option.bind,TileShape.axisDim,withLeft,rightLoaded]
  try rfl

theorem left_trace (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 131072 ≤ bounds input) :
    Trace (OriginalGram.model rest) bounds (leftCode stem input output) s (withLeft stem input s g) := by
  have addresses (row : Fin 128) (lane : Fin 256) := CandidateGram.left_layout g row lane
  constructor
  · exact (load_left rest stem input output s g ready group).trans
      (congrArg (fun x : Values Carrier .bf16 [128,256] => some (s.setReg (stem ++ "_left") .bf16 [128,256] x))
        (loaded_left input s g))
  · simp [leftCode,groupBody,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

theorem right_trace (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 131072 ≤ bounds input) :
    Trace (OriginalGram.model rest) bounds (rightCode stem input output) (withLeft stem input s g) (withRight stem input s g) := by
  have addresses (lane : Fin 256) (col : Fin 128) := CandidateGram.right_layout g lane col
  constructor
  · exact (load_right rest stem input output s g ready group).trans
      (congrArg (fun x : Values Carrier .bf16 [256,128] => some ((withLeft stem input s g).setReg (stem ++ "_right") .bf16 [256,128] x))
        (loaded_right input s g))
  · simp [rightCode,groupBody,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

def afterResult (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4) : State Carrier :=
  let dot := (withRight stem input s g).setReg (stem ++ "_value") .fp32 [128,128]
    (values (scalar (word rest)) .bf16 .bf16 [] (lhsBlock input s g) (rhsBlock input s g))
  let result := dot.setReg (stem ++ "_value") .bf16 [128,128]
    (fun i => (gramBlock rest input s g i).read .bf16)
  (TileShape.allIndices [128,128]).foldl
    (fun t i => t.write output (g.val * 16384 + i.1.val * 128 + i.2.1.val)
      (gramBlock rest input s g i)) result

theorem result_trace (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (outputBound : 65536 ≤ bounds output) :
    Trace (OriginalGram.model rest) bounds (resultCode stem input output) (withRight stem input s g) (afterResult rest stem input output s g) := by
  constructor
  · simp [resultCode,groupBody,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,bop,store,Region.cast,
      ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      Option.bind,TileShape.axisDim,withLeft,withRight,afterResult,State.scatter_regs,supported_dot,
      ofFloat,toFloat,gramBlock]
    try rfl
  · simp [resultCode,groupBody,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,ready.row,ready.col,ready.lane,group,State.setReg,numeric,bop,store,Region.cast,
      ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      Option.bind,TileShape.axisDim,withLeft,withRight,State.scatter_regs,supported_dot,ofFloat,toFloat,
      Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
    intro row col
    have hg := g.isLt
    have hr := row.isLt
    have hc := col.isLt
    exact Nat.lt_of_lt_of_le (by omega) outputBound

theorem group_trace (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) (group : s.regs .nat [] (stem ++ "_group") = some (fun _ => g.val))
    (bounds : RegionName → Nat) (inputBound : 131072 ≤ bounds input)
    (outputBound : 65536 ≤ bounds output) :
    Trace (OriginalGram.model rest) bounds (groupBody stem input output) s (afterResult rest stem input output s g) := by
  rw [group_parts]
  exact (left_trace rest stem input output s g ready group bounds inputBound).concat
    ((right_trace rest stem input output s g ready group bounds inputBound).concat (result_trace rest stem input output s g ready group bounds outputBound))

theorem group_result_indices (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (ready : Indexed stem s) : Indexed stem (afterResult rest stem input output s g) := by
  constructor <;> simp [afterResult,State.scatter_regs,withRight,withLeft,State.setReg,ready.row,ready.col,ready.lane]

theorem group_result_frame (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ i < g.val * 16384 ∨ g.val * 16384 + 16384 ≤ i) :
    (afterResult rest stem input output s g).mem r i = s.mem r i := by
  unfold afterResult
  exact block_frame 128 128 (g.val * 16384) output _ _ r i outside


theorem group_result_at (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (i j : Fin 128) :
    (afterResult rest stem input output s g).mem output
      (g.val * 16384 + (i.val * 128 + j.val)) = gramBlock rest input s g (i,j,PUnit.unit) := by
  have rowBound := i.isLt
  have colBound := j.isLt
  have inside : i.val * 128 + j.val < 128 * 128 := by omega
  have row : (i.val * 128 + j.val) / 128 = i.val := by omega
  have col : (i.val * 128 + j.val) % 128 = j.val := by omega
  have index : DenseTile.matrixIndex 128 128 (i.val * 128 + j.val) inside = (i,j,PUnit.unit) := by
    unfold DenseTile.matrixIndex
    exact Prod.ext (Fin.ext row) (Prod.ext (Fin.ext col) rfl)
  unfold afterResult
  rw [block_at 128 128 (g.val * 16384) output _ _ ⟨_,inside⟩,index]

#axiomsClean source_exact
#axiomsClean next_source_exact
#axiomsClean indices_exact
#axiomsClean group_trace
#axiomsClean group_result_indices
#axiomsClean group_result_frame
#axiomsClean group_result_at


attribute [local irreducible] afterResult groupBody

private theorem sameInputGram (rest : Algebra Carrier) (input : RegionName) (s t : State Carrier) (g : Fin 4)
    (retainedInput : ∀ i, t.mem input i = s.mem input i) (i : TileIndex [128,128]) :
    gramBlock rest input t g i = gramBlock rest input s g i := by
  have lhs : lhsBlock input t g = lhsBlock input s g := by
    funext j
    exact congrArg (fun cell => cell.read .bf16) (retainedInput _)
  have rhs : rhsBlock input t g = rhsBlock input s g := by
    funext j
    exact congrArg (fun cell => cell.read .bf16) (retainedInput _)
  simp only [gramBlock,lhs,rhs]

private theorem groupFrame (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (cur : Fin 4) :
    GroupFrame output cur.val (cur.val + 1) s (afterResult rest stem input output (MatrixAxes.withGroup stem cur.val s) cur) := by
  intro r i outside
  have reduced : r ≠ output ∨
      i < cur.val * 16384 ∨ cur.val * 16384 + 16384 ≤ i := by
    simpa only [OutsideGroups,Nat.add_mul,Nat.one_mul] using outside
  exact group_result_frame rest stem input output (MatrixAxes.withGroup stem cur.val s) cur r i reduced

private theorem gramAtOffset (rest : Algebra Carrier) (stem : String) (input output : RegionName) (s : State Carrier) (g : Fin 4)
    (i : TileIndex [128,128]) :
    (afterResult rest stem input output s g).mem output (dotOffset g.val i) = gramBlock rest input s g i := by
  rcases i with ⟨row,col,⟨⟩⟩
  simpa only [dotOffset,Nat.add_assoc] using group_result_at rest stem input output s g row col

theorem run_all (rest : Algebra Carrier) (stem : String) (input output : RegionName) (bounds : RegionName → Nat)
    (readBound : 131072 ≤ bounds input) (writeBound : 65536 ≤ bounds output) (inputNe : input ≠ output)
    (s : State Carrier) :
    ∃ t, Trace (OriginalGram.model rest) bounds (source stem input output).surfaceBody s t ∧
      (∀ (g : Fin 4) (i j : Fin 128),
        t.mem output (g.val * 16384 + (i.val * 128 + j.val)) =
          gramBlock rest input s g (i,j,PUnit.unit)) ∧
      (∀ (r : RegionName) i, (r ≠ output ∨ 65536 ≤ i) → t.mem r i = s.mem r i) := by
  let model := OriginalGram.model rest
  let seed := MatrixAxes.withAxes stem 128 128 256 s
  let invariant (t : State Carrier) : Prop :=
    Indexed stem t ∧ ∀ i, t.mem input i = s.mem input i
  let groupOf (g : Nat) : Fin 4 := ⟨g % 4, Nat.mod_lt g (by decide)⟩
  let expected (g : Nat) (i : TileIndex [128,128]) := gramBlock rest input s (groupOf g) i
  have stepper (cur : Nat) (t : State Carrier) (inside : cur < 4) (ready : invariant t) :
      ∃ u, run model (groupBody stem input output) (t.setReg (stem ++ "_group") .nat [] (fun _ => cur)) = some u ∧
        Safety.traceSafeList model bounds (groupBody stem input output) (t.setReg (stem ++ "_group") .nat [] (fun _ => cur)) ∧
        invariant u ∧ GroupFrame output cur (cur + 1) t u ∧
        ∀ i, u.mem output (dotOffset cur i) = expected cur i := by
    let g : Fin 4 := ⟨cur, inside⟩
    let active := MatrixAxes.withGroup stem cur t
    let next := afterResult rest stem input output active g
    have regs : Indexed stem active := MatrixAxes.group_ready stem cur 128 128 256 t ready.1
    have trace := group_trace rest stem input output active g regs (MatrixAxes.group_reg stem cur t) bounds readBound writeBound
    have frame : GroupFrame output cur (cur + 1) t next := groupFrame rest stem input output t g
    have unchanged (i : Nat) : active.mem input i = s.mem input i := ready.2 i
    have retained : invariant next :=
      ⟨group_result_indices rest stem input output active g regs, fun i =>
        (frame input i (Or.inl inputNe)).trans (ready.2 i)⟩
    refine ⟨next,trace.1,trace.2,retained,frame,?_⟩
    intro i
    have groupEq : g = groupOf cur := Fin.ext (Nat.mod_eq_of_lt inside).symm
    calc
      _ = gramBlock rest input active g i := gramAtOffset rest stem input output active g i
      _ = gramBlock rest input s g i := sameInputGram rest input s active g unchanged i
      _ = _ := congrArg (fun j => gramBlock rest input s j i) groupEq
  have initial : invariant seed := ⟨MatrixAxes.axes_ready stem 128 128 256 s,fun _ => rfl⟩
  obtain ⟨t,ran,safe,_,frame,word⟩ := group_range model bounds (stem ++ "_group") (groupBody stem input output) 4
    output expected invariant stepper 0 (by decide) seed initial
  have head : Trace model bounds (indices stem input output) s seed := by
    rw [indices_exact]
    exact MatrixAxes.axes_trace model bounds stem 128 128 256 s
  have all : Trace model bounds (source stem input output).surfaceBody s t := by
    rw [group_loop]
    exact head.concat (Trace.rangeStmt ran safe)
  refine ⟨t,all,?_,?_⟩
  · intro g i j
    have found := word g.val (Nat.zero_le _) g.isLt (i,j,PUnit.unit)
    have groupEq : groupOf g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
    have expectedWord : expected g.val (i,j,PUnit.unit) =
        gramBlock rest input s g (i,j,PUnit.unit) :=
      congrArg (fun group => gramBlock rest input s group (i,j,PUnit.unit)) groupEq
    simpa only [dotOffset,Nat.add_assoc] using found.trans expectedWord
  · intro r i outside
    exact frame r i (outside.imp_right Or.inr)

#axiomsClean run_all

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateGram.Parameterized

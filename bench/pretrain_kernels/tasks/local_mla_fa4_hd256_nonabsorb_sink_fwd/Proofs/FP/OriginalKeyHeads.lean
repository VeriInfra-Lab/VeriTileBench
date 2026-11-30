import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.OriginalKeyHeads
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal37 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vto_copy_21_ptr : RegionName := "vto_copy_21"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    r39_row = tl.arange($(rows))
    r39_col = tl.arange($(cols))
    r39_lane = tl.arange($(256))
    r39_left = tl.load($(vto_copy_21_ptr) + ((((((r39_row[:, None] * $(256)) + r39_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r39_row[:, None] * $(256)) + r39_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r39_row[:, None] * $(256)) + r39_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r39_right = tl.load($(vto_copy_5_ptr) + (((r39_col[None, :] % $(3584)) * $(256)) + (r39_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r39_value = tl.dot(r39_left, r39_right)
    r39_value = r39_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r39_row[:, None] * $(3584)) + r39_col[None, :]), r39_value)
  }

theorem widthOriginal37_exact : (widthOriginal37 256 3584).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 205).take 8 := rfl

def startOriginal37 (rows cols : Nat) := (widthOriginal37 rows cols).surfaceBody.take 3

def bodyOriginal37 (rows cols : Nat) := (widthOriginal37 rows cols).surfaceBody.drop 3

theorem splitOriginal37 (rows cols : Nat) :
    (widthOriginal37 rows cols).surfaceBody = startOriginal37 rows cols ++ bodyOriginal37 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal37 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r39_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r39_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r39_lane"=some (fun i=>i.1.val)

def prepareOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startOriginal37 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal37 rows cols (prepareOriginal37 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal37,State.setReg]

theorem safePrepareOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startOriginal37 rows cols) s := by
  simp [startOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal37 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyOriginal37 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal37 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤3584)
    (source0 : 65536≤b "vto_copy_21") (source1 : 917504≤b "vto_copy_5") (out : 917504≤b "vmm_3") :
    Safety.traceSafeList (projectionModel rest) b (bodyOriginal37 rows cols) s := by
  simp [bodyOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] prepareOriginal37 workOriginal37 in
theorem phaseOriginal37At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤3584) (source0 : 65536≤b "vto_copy_21") (source1 : 917504≤b "vto_copy_5") (out : 917504≤b "vmm_3") :
    ∃ t, Trace (projectionModel rest) b (widthOriginal37 rows cols).surfaceBody s t := by
  let init := prepareOriginal37 rest rows cols s
  let axes := preparedOriginal37 rest rows cols s
  let work := workOriginal37 rest rows cols init.val axes
  have first : Trace (projectionModel rest) b (startOriginal37 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal37 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal37 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal37 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal37]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal37 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "vto_copy_21") (source1 : 917504≤b "vto_copy_5") (out : 917504≤b "vmm_3") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 205).take 8) s t := by
  simpa only [widthOriginal37_exact] using phaseOriginal37At rest 256 3584 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal37

set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

theorem injOriginal37 (rows cols : Nat)  (fit : cols≤3584) :
    Function.Injective (fun j : TileIndex [rows,cols] =>  j.1.val*3584+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change  r.val*3584+c.val= r'.val*3584+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem wordsOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : AxesOriginal37 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤3584)
    (inputs : MemoryAs s "vto_copy_21" 65536 (fun _=>bf one16))
    (weights : MemoryAs s "vto_copy_5" 917504
      (fun a=>bf (if a/256%448=0 ∧ a%256=0 then keyWord else plus16))) (i : TileIndex [rows,cols]) :
    (workOriginal37 rest rows cols s  axes).val.mem "vmm_3" ( i.1.val*3584+i.2.1.val)=
      bf (headLane Bool.false (decide (i.2.1.val%448=0))) := by
  simp only [workOriginal37]
  erw [State.scatter_readback (shape:=[rows,cols]) "vmm_3" (fun j=> j.1.val*3584+j.2.1.val)
    _ _ i (injOriginal37 rows cols  colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "vto_copy_21" ((i.1.val*256+l.val)/32768%2*32768+(i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "vto_copy_5" (i.2.1.val%3584*256+l.val%256)).read .bf16 =
        store16 (headLane Bool.false (decide (i.2.1.val%448=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : ((i.2.1.val%3584*256+l.val%256)/256%448=0 ∧ (i.2.1.val%3584*256+l.val%256)%256=0) ↔
      i.2.1.val%448=0 ∧ l.val=0 := by
      omega
    by_cases h : i.2.1.val%448=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%448=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ ((i.2.1.val%3584*256+l.val%256)/256%448=0 ∧ (i.2.1.val%3584*256+l.val%256)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%448=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply head_projection_word (projectionRest rest) (show 0<256 by decide) _ _ _ Bool.false
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false] using rhs l

#axiomsClean wordsOriginal37

set_option maxRecDepth 23000
set_option maxHeartbeats 19000000

theorem matrixFrameOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal37 rows cols s) (colsFit : cols≤3584) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm_3" ∨ 917504≤off) :
    (workOriginal37 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal37]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_3"
    (fun j=> j.1.val*3584+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*3584+j.2.1.val
      omega)) _

private theorem prepareOriginal37_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareOriginal37 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean matrixFrameOriginal37
#axiomsClean prepareOriginal37_mem

private def keyProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workOriginal37 rest rows cols (prepareOriginal37 rest rows cols s).val
    (preparedOriginal37 rest rows cols s)).val

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem keyProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 3584)
    (leftFit : 65536 ≤ b "vto_copy_21") (rightFit : 917504 ≤ b "vto_copy_5")
    (resultFit : 917504 ≤ b "vmm_3") :
    Trace (projectionModel rest) b (widthOriginal37 rows cols).surfaceBody s
      (keyProjectionResult rest rows cols s) := by
  let initial := prepareOriginal37 rest rows cols s
  let ready := preparedOriginal37 rest rows cols s
  let work := workOriginal37 rest rows cols initial.val ready
  have first : Trace (projectionModel rest) b (startOriginal37 rows cols) s initial.val :=
    ⟨initial.property, safePrepareOriginal37 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal37 rows cols) initial.val work.val :=
    ⟨work.property, safeWorkOriginal37 rest rows cols initial.val ready b
      rowsFit colsFit leftFit rightFit resultFit⟩
  rw [splitOriginal37]
  exact first.concat last

#axiomsClean keyProjection_trace

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem keyProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 3584) (r : RegionName) (off : Nat)
    (outside : r ≠ "vmm_3" ∨ 917504 ≤ off) :
    (keyProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareOriginal37 rest rows cols s).val
  let axes : AxesOriginal37 rows cols initial := preparedOriginal37 rest rows cols s
  let final : State Word := (workOriginal37 rest rows cols initial axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameOriginal37 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareOriginal37_mem rest rows cols s)
  exact kept.trans before

#axiomsClean keyProjection_frame

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem keyProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "vto_copy_21" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16))) :
    MemoryAs (keyProjectionResult rest rows 3584 s) "vmm_3" (rows * 3584)
      (fun a => bf (headLane Bool.false (decide (a % 448 = 0)))) := by
  let initial : State Word := (prepareOriginal37 rest rows 3584 s).val
  have mem : initial.mem = s.mem := prepareOriginal37_mem rest rows 3584 s
  have newLeft : MemoryAs initial "vto_copy_21" 65536 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 3584) := bf (headLane Bool.false (decide (col.val % 448 = 0)))
  have readback (i : TileIndex [rows, 3584]) :
      (keyProjectionResult rest rows 3584 s).mem "vmm_3" (i.1.val * 3584 + i.2.1.val) =
        v i.2.1 :=
    wordsOriginal37 rest rows 3584 initial (preparedOriginal37 rest rows 3584 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
  have flat := flattenWords (rows := rows) (width := 3584) "vmm_3"
    (keyProjectionResult rest rows 3584 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  rw [show off % 3584 % 448 = off % 448 by omega] at observed
  exact observed

#axiomsClean keyProjection_words

theorem executeWordsOriginal37 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "vto_copy_21" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)))
    (leftFit : 65536 ≤ b "vto_copy_21") (rightFit : 917504 ≤ b "vto_copy_5")
    (resultFit : 917504 ≤ b "vmm_3") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 205).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "vmm_3" ∨ 917504 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "vmm_3" 917504 (fun a => bf (headLane Bool.false (decide (a % 448 = 0)))) :=
  ⟨keyProjectionResult rest 256 3584 s,
    by simpa only [widthOriginal37_exact] using
      keyProjection_trace rest 256 3584 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    keyProjection_frame rest 256 3584 s (Nat.le_refl _) (Nat.le_refl _),
    keyProjection_words rest 256 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsOriginal37

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.OriginalKeyHeads

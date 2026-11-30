import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original27MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot

open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

structure Layout where
  stem : String
  left : RegionName
  right : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r29","vto_copy_19","vto_copy_2","vmm_1"⟩
def candidateLayout : Layout := ⟨"r27","candidate_vto_copy_19","candidate_vto_copy_2","candidate_vmm_1"⟩

def code (layout : Layout) (rows cols : Nat) : ComputeKernel :=
  let vto_copy_2_ptr := layout.right
  let vto_copy_17_ptr := layout.left
  let vmm_1_ptr := layout.result
  muon_register_template [
    "r27_row" => layout.stem ++ "_row", "r27_col" => layout.stem ++ "_col",
    "r27_lane" => layout.stem ++ "_lane", "r27_left" => layout.stem ++ "_left",
    "r27_right" => layout.stem ++ "_right", "r27_value" => layout.stem ++ "_value"]
  (triton {
    r27_row = tl.arange($(rows))
    r27_col = tl.arange($(cols))
    r27_lane = tl.arange($(256))
    r27_left = tl.load($(vto_copy_17_ptr) + ((((((r27_row[:, None] * $(256)) + r27_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r27_row[:, None] * $(256)) + r27_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r27_row[:, None] * $(256)) + r27_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r27_right = tl.load($(vto_copy_2_ptr) + (((r27_col[None, :] % $(2048)) * $(256)) + (r27_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r27_value = tl.dot(r27_left, r27_right)
    r27_value = r27_value.to(tl.bfloat16)
    tl.store($(vmm_1_ptr) + ((r27_row[:, None] * $(2048)) + r27_col[None, :]), r27_value)
  })

def indexCode (layout : Layout) (rows cols : Nat) := (code layout rows cols).surfaceBody.take 3

def dotCode (layout : Layout) (rows cols : Nat) := (code layout rows cols).surfaceBody.drop 3

theorem code_parts (layout : Layout) (rows cols : Nat) :
    (code layout rows cols).surfaceBody = indexCode layout rows cols ++ dotCode layout rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (layout : Layout) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] (layout.stem ++ "_row")=some (fun i=>i.1.val)
  col : s.regs .nat [cols] (layout.stem ++ "_col")=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] (layout.stem ++ "_lane")=some (fun i=>i.1.val)

def prepare (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (indexCode layout rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [indexCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem indexes (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes layout rows cols (prepare layout rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg,String.append_right_inj]

theorem prepare_safe (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (indexCode layout rows cols) s := by
  simp [indexCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def multiply (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes layout rows cols s) :
    {t : State Word // run (projectionModel rest) (dotCode layout rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [dotCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem multiply_safe (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes layout rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤2048)
    (source0 : 65536≤b layout.left) (source1 : 524288≤b layout.right) (out : 524288≤b layout.result) :
    Safety.traceSafeList (projectionModel rest) b (dotCode layout rows cols) s := by
  simp [dotCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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


theorem word_at (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : Axes layout rows cols s) (rowsFit : rows≤256) (colsFit : cols≤2048)
    (inputs : MemoryAs s layout.left 65536 (fun _=>bf one16))
    (weights : MemoryAs s layout.right 524288
      (fun a=>bf (if a/256%256=0 ∧ a%256=0 then queryWord else plus16))) (i : TileIndex [rows,cols]) :
    (multiply layout rest rows cols s  axes).val.mem layout.result ( i.1.val*2048+i.2.1.val)=
      bf (headLane Bool.true (decide (i.2.1.val%256=0))) := by
  simp only [multiply]
  erw [State.scatter_readback (shape:=[rows,cols]) layout.result (fun j=> j.1.val*2048+j.2.1.val)
    _ _ i (injOriginal27 rows cols  colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem layout.left ((i.1.val*256+l.val)/32768%2*32768+(i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem layout.right (i.2.1.val%2048*256+l.val%256)).read .bf16 =
        store16 (headLane Bool.true (decide (i.2.1.val%256=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : ((i.2.1.val%2048*256+l.val%256)/256%256=0 ∧ (i.2.1.val%2048*256+l.val%256)%256=0) ↔
      i.2.1.val%256=0 ∧ l.val=0 := by
      omega
    by_cases h : i.2.1.val%256=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%256=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ ((i.2.1.val%2048*256+l.val%256)/256%256=0 ∧ (i.2.1.val%2048*256+l.val%256)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%256=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply head_projection_word (projectionRest rest) (show 0<256 by decide) _ _ _ Bool.true
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false] using rhs l


theorem multiply_frame (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes layout rows cols s) (colsFit : cols≤2048) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠layout.result ∨ 524288≤off) :
    (multiply layout rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [multiply]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) layout.result
    (fun j=> j.1.val*2048+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*2048+j.2.1.val
      omega)) _

private theorem prepare_mem (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare layout rest rows cols s).val.mem = s.mem := rfl

#axiomsClean multiply_frame
#axiomsClean prepare_mem

private def projectionResult (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (multiply layout rest rows cols (prepare layout rest rows cols s).val
    (indexes layout rest rows cols s)).val

attribute [local irreducible] prepare multiply in
private theorem projection_trace (layout : Layout) (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048)
    (leftFit : 65536 ≤ b layout.left) (rightFit : 524288 ≤ b layout.right)
    (resultFit : 524288 ≤ b layout.result) :
    Trace (projectionModel rest) b (code layout rows cols).surfaceBody s
      (projectionResult layout rest rows cols s) := by
  let initial := prepare layout rest rows cols s
  let ready := indexes layout rest rows cols s
  let work := multiply layout rest rows cols initial.val ready
  have first : Trace (projectionModel rest) b (indexCode layout rows cols) s initial.val :=
    ⟨initial.property, prepare_safe layout rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (dotCode layout rows cols) initial.val work.val :=
    ⟨work.property, multiply_safe layout rest rows cols initial.val ready b
      rowsFit colsFit leftFit rightFit resultFit⟩
  rw [code_parts layout]
  exact first.concat last

#axiomsClean projection_trace

attribute [local irreducible] prepare multiply in
private theorem projection_frame (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048) (r : RegionName) (off : Nat)
    (outside : r ≠ layout.result ∨ 524288 ≤ off) :
    (projectionResult layout rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepare layout rest rows cols s).val
  let axes : Axes layout rows cols initial := indexes layout rest rows cols s
  let final : State Word := (multiply layout rest rows cols initial axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    multiply_frame layout rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepare_mem layout rest rows cols s)
  exact kept.trans before

#axiomsClean projection_frame

attribute [local irreducible] prepare multiply in
private theorem projection_words (layout : Layout) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s layout.left 65536 (fun _ => bf one16))
    (weights : MemoryAs s layout.right 524288
      (fun a => bf (if a / 256 % 256 = 0 ∧ a % 256 = 0 then queryWord else plus16))) :
    MemoryAs (projectionResult layout rest rows 2048 s) layout.result (rows * 2048)
      (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) := by
  let initial : State Word := (prepare layout rest rows 2048 s).val
  have mem : initial.mem = s.mem := prepare_mem layout rest rows 2048 s
  have newLeft : MemoryAs initial layout.left 65536 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial layout.right 524288
      (fun a => bf (if a / 256 % 256 = 0 ∧ a % 256 = 0 then queryWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 2048) := bf (headLane Bool.true (decide (col.val % 256 = 0)))
  have readback (i : TileIndex [rows, 2048]) :
      (projectionResult layout rest rows 2048 s).mem layout.result (i.1.val * 2048 + i.2.1.val) =
        v i.2.1 :=
    word_at layout rest rows 2048 initial (indexes layout rest rows 2048 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
  have flat := flattenWords (rows := rows) (width := 2048) layout.result
    (projectionResult layout rest rows 2048 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  rw [show off % 2048 % 256 = off % 256 by omega] at observed
  exact observed

#axiomsClean projection_words

theorem execute (layout : Layout) (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s layout.left 65536 (fun _ => bf one16))
    (weights : MemoryAs s layout.right 524288
      (fun a => bf (if a / 256 % 256 = 0 ∧ a % 256 = 0 then queryWord else plus16)))
    (leftFit : 65536 ≤ b layout.left) (rightFit : 524288 ≤ b layout.right)
    (resultFit : 524288 ≤ b layout.result) :
    ∃ t, Trace (projectionModel rest) b (code layout 256 2048).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ layout.result ∨ 524288 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t layout.result 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))) :=
  ⟨projectionResult layout rest 256 2048 s,
    projection_trace layout rest 256 2048 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    projection_frame layout rest 256 2048 s (Nat.le_refl _) (Nat.le_refl _),
    projection_words layout rest 256 s (Nat.le_refl _) inputs weights⟩

#axiomsClean execute

theorem original_source :
    (code originalLayout 256 2048).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 148).take 8 := rfl

theorem candidate_source :
    (code candidateLayout 256 2048).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 139).take 8 := rfl

#axiomsClean original_source
#axiomsClean candidate_source

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot

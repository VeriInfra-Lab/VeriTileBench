import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateValueHeads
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

def widthCandidate50 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r52_row = tl.arange($(rows))
    r52_col = tl.arange($(cols))
    r52_lane = tl.arange($(256))
    for r52_group in range($(1)) {
      r52_left = tl.load($(candidate_vto_copy_21_ptr) + ((((((((((r52_row[:, None] * $(256)) + r52_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r52_row[:, None] * $(256)) + r52_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r52_row[:, None] * $(256)) + r52_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r52_row[:, None] * $(256)) + r52_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r52_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r52_lane[:, None] * $(2048)) + r52_col[None, :]) / $(256)) % $(8)) * $(114688)) + ((((r52_lane[:, None] * $(2048)) + r52_col[None, :]) % $(256)) * $(256)) + ((((r52_lane[:, None] * $(2048)) + r52_col[None, :]) / $(2048)) % $(256)) + $(49152)), dtype=tl.bfloat16)
      r52_value = tl.dot(r52_left, r52_right)
      r52_value = r52_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_1_ptr) + ((r52_group * $(524288)) + (r52_row[:, None] * $(2048)) + r52_col[None, :]), r52_value)
    }
  }

theorem widthCandidate50_exact : (widthCandidate50 256 2048).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 270).take 4 := rfl

def startCandidate50 (rows cols : Nat) := (widthCandidate50 rows cols).surfaceBody.take 3

def bodyCandidate50 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate50 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate50 (rows cols : Nat) :
    (widthCandidate50 rows cols).surfaceBody = startCandidate50 rows cols ++
      [.forRangeDyn "r52_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate50 rows cols)] := rfl

structure AxesCandidate50 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r52_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r52_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r52_lane"=some (fun i=>i.1.val)

def prepareCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate50 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate50 rows cols (prepareCandidate50 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate50,State.setReg]

theorem safePrepareCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate50 rows cols) s := by
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate50 rows cols) (s.setReg "r52_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤2048) (groupFit : group<1)
    (source0 : 65536≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 524288≤b "candidate_vbmm_1") :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate50 rows cols) (s.setReg "r52_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s) :
    AxesCandidate50 rows cols (workCandidate50 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate50,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate50 workCandidate50 in
theorem phaseCandidate50At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤2048) (source0 : 65536≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 524288≤b "candidate_vbmm_1") :
    ∃ t, Trace (projectionModel rest) b (widthCandidate50 rows cols).surfaceBody s t := by
  let init := prepareCandidate50 rest rows cols s
  have first : Trace (projectionModel rest) b (startCandidate50 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate50 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<1) (axes : AxesCandidate50 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate50 rows cols) (a.setReg "r52_group" .nat [] (fun _=>group)) t ∧ AxesCandidate50 rows cols t := by
    let work := workCandidate50 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate50 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesCandidate50 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r52_group" 1 (bodyCandidate50 rows cols) (AxesCandidate50 rows cols) each init.val (preparedCandidate50 rest rows cols s)
  rw [splitCandidate50]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate50 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 524288≤b "candidate_vbmm_1") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 270).take 4) s t := by
  simpa only [widthCandidate50_exact] using phaseCandidate50At rest 256 2048 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate50

set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

theorem injCandidate50 (rows cols : Nat) (group : Nat) (fit : cols≤2048) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*524288+ j.1.val*2048+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*524288+ r.val*2048+c.val=group*524288+ r'.val*2048+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem wordsCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate50 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤2048)
    (inputs : MemoryAs s "candidate_vto_copy_21" 65536 (fun _=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a=>bf (if a/256%448=0 ∧ a%256=0 then keyWord else plus16))) (i : TileIndex [rows,cols]) :
    (workCandidate50 rest rows cols s group axes).val.mem "candidate_vbmm_1" (group*524288+ i.1.val*2048+i.2.1.val)=
      bf (headLane Bool.false (decide (False))) := by
  simp only [workCandidate50]
  erw [State.scatter_readback (shape:=[rows,cols]) "candidate_vbmm_1" (fun j=>group*524288+ j.1.val*2048+j.2.1.val)
    _ _ i (injCandidate50 rows cols group colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_21" ((((i.1.val*256+l.val)/256%256)*256+l.val%256)/32768%2*32768+(i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_5" ((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)).read .bf16 =
        store16 (headLane Bool.false (decide (False ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : (((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)/256%448=0 ∧ ((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)%256=0) ↔
      False ∧ l.val=0 := by
      have rowStride : (l.val*2048+i.2.1.val)/2048=l.val := by omega
      have sublane : (l.val*2048+i.2.1.val)%256=i.2.1.val%256 := by omega
      have head : (l.val*2048+i.2.1.val)/256%8=i.2.1.val/256 := by omega
      rw [rowStride,sublane,head,Nat.mod_eq_of_lt lane]
      have quotient : (i.2.1.val/256*114688+i.2.1.val%256*256+l.val+49152)/256 =
          i.2.1.val/256*448+i.2.1.val%256+192 := by omega
      rw [quotient]
      have high : (i.2.1.val/256*448+i.2.1.val%256+192)%448=i.2.1.val%256+192 := by omega
      rw [high]
      simp only [false_and,iff_false]
      intro chosen
      have positive : 0 < i.2.1.val%256+192 := by omega
      exact (Nat.ne_of_gt positive) chosen.1
    by_cases h : False ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (False ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ (((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)/256%448=0 ∧ ((l.val*2048+i.2.1.val)/256%8*114688+(l.val*2048+i.2.1.val)%256*256+(l.val*2048+i.2.1.val)/2048%256+49152)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (False ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply head_projection_word (projectionRest rest) (show 0<256 by decide) _ _ _ Bool.false
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false] using rhs l

#axiomsClean wordsCandidate50

set_option maxRecDepth 23000
set_option maxHeartbeats 19000000

theorem matrixFrameCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate50 rows cols s) (colsFit : cols≤2048) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vbmm_1" ∨ 524288≤off) :
    (workCandidate50 rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [workCandidate50]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vbmm_1"
    (fun j=>0*524288+ j.1.val*2048+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*524288+ j.1.val*2048+j.2.1.val
      omega)) _

#axiomsClean matrixFrameCandidate50

private theorem prepareCandidate50_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareCandidate50 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean prepareCandidate50_mem

private def candidateValueCoreProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workCandidate50 rest rows cols (prepareCandidate50 rest rows cols s).val 0
    (preparedCandidate50 rest rows cols s)).val

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem candidateValueCoreProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048)
    (leftFit : 65536 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 524288 ≤ b "candidate_vbmm_1") :
    Trace (projectionModel rest) b (widthCandidate50 rows cols).surfaceBody s
      (candidateValueCoreProjectionResult rest rows cols s) := by
  let initial := prepareCandidate50 rest rows cols s
  let ready := preparedCandidate50 rest rows cols s
  let work := workCandidate50 rest rows cols initial.val 0 ready
  have first : Trace (projectionModel rest) b (startCandidate50 rows cols) s initial.val :=
    ⟨initial.property, safePrepareCandidate50 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyCandidate50 rows cols)
      (initial.val.setReg "r52_group" .nat [] (fun _ => 0)) work.val :=
    ⟨work.property, safeWorkCandidate50 rest rows cols initial.val 0 ready b
      rowsFit colsFit (by decide) leftFit rightFit resultFit⟩
  rw [splitCandidate50]
  exact first.concat (single_loop (projectionModel rest) b "r52_group" _ _ _ last)

#axiomsClean candidateValueCoreProjection_trace

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem candidateValueCoreProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_1" ∨ 524288 ≤ off) :
    (candidateValueCoreProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareCandidate50 rest rows cols s).val
  let axes : AxesCandidate50 rows cols initial := preparedCandidate50 rest rows cols s
  let final : State Word := (workCandidate50 rest rows cols initial 0 axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameCandidate50 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareCandidate50_mem rest rows cols s)
  exact kept.trans before

#axiomsClean candidateValueCoreProjection_frame

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem candidateValueCoreProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16))) :
    MemoryAs (candidateValueCoreProjectionResult rest rows 2048 s) "candidate_vbmm_1" (rows * 2048)
      (fun a => bf (plus16)) := by
  let initial : State Word := (prepareCandidate50 rest rows 2048 s).val
  have mem : initial.mem = s.mem := prepareCandidate50_mem rest rows 2048 s
  have newLeft : MemoryAs initial "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 2048) := bf (headLane Bool.false (decide False))
  have readback (i : TileIndex [rows, 2048]) :
      (candidateValueCoreProjectionResult rest rows 2048 s).mem "candidate_vbmm_1" (i.1.val * 2048 + i.2.1.val) =
        v i.2.1 := by
    have written := wordsCandidate50 rest rows 2048 initial 0 (preparedCandidate50 rest rows 2048 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
    simpa only [candidateValueCoreProjectionResult, Nat.zero_mul, Nat.zero_add, v] using written
  have flat := flattenWords (rows := rows) (width := 2048) "candidate_vbmm_1"
    (candidateValueCoreProjectionResult rest rows 2048 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  exact observed

#axiomsClean candidateValueCoreProjection_words

theorem executeWordsCandidate50 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)))
    (leftFit : 65536 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 524288 ≤ b "candidate_vbmm_1") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 270).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_1" ∨ 524288 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a => bf (plus16)) :=
  ⟨candidateValueCoreProjectionResult rest 256 2048 s,
    by simpa only [widthCandidate50_exact] using
      candidateValueCoreProjection_trace rest 256 2048 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    candidateValueCoreProjection_frame rest 256 2048 s (Nat.le_refl _) (Nat.le_refl _),
    candidateValueCoreProjection_words rest 256 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsCandidate50

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateValueHeads

import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateKeyHeads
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

def widthCandidate49 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  triton {
    r51_row = tl.arange($(rows))
    r51_col = tl.arange($(cols))
    r51_lane = tl.arange($(256))
    for r51_group in range($(1)) {
      r51_left = tl.load($(candidate_vto_copy_21_ptr) + ((((((((((r51_row[:, None] * $(256)) + r51_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r51_row[:, None] * $(256)) + r51_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r51_row[:, None] * $(256)) + r51_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r51_row[:, None] * $(256)) + r51_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r51_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r51_lane[:, None] * $(1536)) + r51_col[None, :]) / $(192)) % $(8)) * $(114688)) + ((((r51_lane[:, None] * $(1536)) + r51_col[None, :]) % $(192)) * $(256)) + ((((r51_lane[:, None] * $(1536)) + r51_col[None, :]) / $(1536)) % $(256))), dtype=tl.bfloat16)
      r51_value = tl.dot(r51_left, r51_right)
      r51_value = r51_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_ptr) + ((r51_group * $(393216)) + (r51_row[:, None] * $(1536)) + r51_col[None, :]), r51_value)
    }
  }

theorem widthCandidate49_exact : (widthCandidate49 256 1536).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 266).take 4 := rfl

def startCandidate49 (rows cols : Nat) := (widthCandidate49 rows cols).surfaceBody.take 3

def bodyCandidate49 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate49 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate49 (rows cols : Nat) :
    (widthCandidate49 rows cols).surfaceBody = startCandidate49 rows cols ++
      [.forRangeDyn "r51_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate49 rows cols)] := rfl

structure AxesCandidate49 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r51_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r51_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r51_lane"=some (fun i=>i.1.val)

def prepareCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate49 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate49 rows cols (prepareCandidate49 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate49,State.setReg]

theorem safePrepareCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate49 rows cols) s := by
  simp [startCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate49 rows cols) (s.setReg "r51_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1536) (groupFit : group<1)
    (source0 : 65536≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 393216≤b "candidate_vbmm") :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate49 rows cols) (s.setReg "r51_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s) :
    AxesCandidate49 rows cols (workCandidate49 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate49,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate49 workCandidate49 in
theorem phaseCandidate49At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤1536) (source0 : 65536≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 393216≤b "candidate_vbmm") :
    ∃ t, Trace (projectionModel rest) b (widthCandidate49 rows cols).surfaceBody s t := by
  let init := prepareCandidate49 rest rows cols s
  have first : Trace (projectionModel rest) b (startCandidate49 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate49 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<1) (axes : AxesCandidate49 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate49 rows cols) (a.setReg "r51_group" .nat [] (fun _=>group)) t ∧ AxesCandidate49 rows cols t := by
    let work := workCandidate49 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate49 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesCandidate49 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r51_group" 1 (bodyCandidate49 rows cols) (AxesCandidate49 rows cols) each init.val (preparedCandidate49 rest rows cols s)
  rw [splitCandidate49]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate49 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 393216≤b "candidate_vbmm") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 266).take 4) s t := by
  simpa only [widthCandidate49_exact] using phaseCandidate49At rest 256 1536 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate49

set_option maxRecDepth 21000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

theorem injCandidate49 (rows cols : Nat) (group : Nat) (fit : cols≤1536) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*393216+ j.1.val*1536+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*393216+ r.val*1536+c.val=group*393216+ r'.val*1536+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem wordsCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate49 rows cols s) (rowsFit : rows≤256) (colsFit : cols≤1536)
    (inputs : MemoryAs s "candidate_vto_copy_21" 65536 (fun _=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a=>bf (if a/256%448=0 ∧ a%256=0 then keyWord else plus16))) (i : TileIndex [rows,cols]) :
    (workCandidate49 rest rows cols s group axes).val.mem "candidate_vbmm" (group*393216+ i.1.val*1536+i.2.1.val)=
      bf (headLane Bool.false (decide (i.2.1.val%192=0))) := by
  simp only [workCandidate49]
  erw [State.scatter_readback (shape:=[rows,cols]) "candidate_vbmm" (fun j=>group*393216+ j.1.val*1536+j.2.1.val)
    _ _ i (injCandidate49 rows cols group colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_21" ((((i.1.val*256+l.val)/256%256)*256+l.val%256)/32768%2*32768+(i.1.val*256+l.val)/256%128*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_5" ((l.val*1536+i.2.1.val)/192%8*114688+(l.val*1536+i.2.1.val)%192*256+(l.val*1536+i.2.1.val)/1536%256)).read .bf16 =
        store16 (headLane Bool.false (decide (i.2.1.val%192=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : (((l.val*1536+i.2.1.val)/192%8*114688+(l.val*1536+i.2.1.val)%192*256+(l.val*1536+i.2.1.val)/1536%256)/256%448=0 ∧ ((l.val*1536+i.2.1.val)/192%8*114688+(l.val*1536+i.2.1.val)%192*256+(l.val*1536+i.2.1.val)/1536%256)%256=0) ↔
      i.2.1.val%192=0 ∧ l.val=0 := by
      have rowStride : (l.val*1536+i.2.1.val)/1536=l.val := by omega
      have sublane : (l.val*1536+i.2.1.val)%192=i.2.1.val%192 := by omega
      have head : (l.val*1536+i.2.1.val)/192%8=i.2.1.val/192 := by omega
      rw [rowStride,sublane,head,Nat.mod_eq_of_lt lane]
      omega
    by_cases h : i.2.1.val%192=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ (((l.val*1536+i.2.1.val)/192%8*114688+(l.val*1536+i.2.1.val)%192*256+(l.val*1536+i.2.1.val)/1536%256)/256%448=0 ∧ ((l.val*1536+i.2.1.val)/192%8*114688+(l.val*1536+i.2.1.val)%192*256+(l.val*1536+i.2.1.val)/1536%256)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply head_projection_word (projectionRest rest) (show 0<256 by decide) _ _ _ Bool.false
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false] using rhs l

#axiomsClean wordsCandidate49

set_option maxRecDepth 23000
set_option maxHeartbeats 19000000

theorem matrixFrameCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate49 rows cols s) (colsFit : cols≤1536) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vbmm" ∨ 393216≤off) :
    (workCandidate49 rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [workCandidate49]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vbmm"
    (fun j=>0*393216+ j.1.val*1536+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*393216+ j.1.val*1536+j.2.1.val
      omega)) _

#axiomsClean matrixFrameCandidate49

private theorem prepareCandidate49_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareCandidate49 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean prepareCandidate49_mem

private def candidateKeyCoreProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workCandidate49 rest rows cols (prepareCandidate49 rest rows cols s).val 0
    (preparedCandidate49 rest rows cols s)).val

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem candidateKeyCoreProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1536)
    (leftFit : 65536 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 393216 ≤ b "candidate_vbmm") :
    Trace (projectionModel rest) b (widthCandidate49 rows cols).surfaceBody s
      (candidateKeyCoreProjectionResult rest rows cols s) := by
  let initial := prepareCandidate49 rest rows cols s
  let ready := preparedCandidate49 rest rows cols s
  let work := workCandidate49 rest rows cols initial.val 0 ready
  have first : Trace (projectionModel rest) b (startCandidate49 rows cols) s initial.val :=
    ⟨initial.property, safePrepareCandidate49 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyCandidate49 rows cols)
      (initial.val.setReg "r51_group" .nat [] (fun _ => 0)) work.val :=
    ⟨work.property, safeWorkCandidate49 rest rows cols initial.val 0 ready b
      rowsFit colsFit (by decide) leftFit rightFit resultFit⟩
  rw [splitCandidate49]
  exact first.concat (single_loop (projectionModel rest) b "r51_group" _ _ _ last)

#axiomsClean candidateKeyCoreProjection_trace

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem candidateKeyCoreProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1536) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm" ∨ 393216 ≤ off) :
    (candidateKeyCoreProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareCandidate49 rest rows cols s).val
  let axes : AxesCandidate49 rows cols initial := preparedCandidate49 rest rows cols s
  let final : State Word := (workCandidate49 rest rows cols initial 0 axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameCandidate49 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareCandidate49_mem rest rows cols s)
  exact kept.trans before

#axiomsClean candidateKeyCoreProjection_frame

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem candidateKeyCoreProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16))) :
    MemoryAs (candidateKeyCoreProjectionResult rest rows 1536 s) "candidate_vbmm" (rows * 1536)
      (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) := by
  let initial : State Word := (prepareCandidate49 rest rows 1536 s).val
  have mem : initial.mem = s.mem := prepareCandidate49_mem rest rows 1536 s
  have newLeft : MemoryAs initial "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 1536) := bf (headLane Bool.false (decide (col.val % 192 = 0)))
  have readback (i : TileIndex [rows, 1536]) :
      (candidateKeyCoreProjectionResult rest rows 1536 s).mem "candidate_vbmm" (i.1.val * 1536 + i.2.1.val) =
        v i.2.1 := by
    have written := wordsCandidate49 rest rows 1536 initial 0 (preparedCandidate49 rest rows 1536 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
    simpa only [candidateKeyCoreProjectionResult, Nat.zero_mul, Nat.zero_add, v] using written
  have flat := flattenWords (rows := rows) (width := 1536) "candidate_vbmm"
    (candidateKeyCoreProjectionResult rest rows 1536 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  rw [show off % 1536 % 192 = off % 192 by omega] at observed
  exact observed

#axiomsClean candidateKeyCoreProjection_words

theorem executeWordsCandidate49 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)))
    (leftFit : 65536 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 393216 ≤ b "candidate_vbmm") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 266).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm" ∨ 393216 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "candidate_vbmm" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) :=
  ⟨candidateKeyCoreProjectionResult rest 256 1536 s,
    by simpa only [widthCandidate49_exact] using
      candidateKeyCoreProjection_trace rest 256 1536 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    candidateKeyCoreProjection_frame rest 256 1536 s (Nat.le_refl _) (Nat.le_refl _),
    candidateKeyCoreProjection_words rest 256 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsCandidate49

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateKeyHeads

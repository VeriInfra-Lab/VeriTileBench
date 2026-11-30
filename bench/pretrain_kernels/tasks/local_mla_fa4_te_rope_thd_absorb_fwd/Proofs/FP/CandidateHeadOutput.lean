import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.HeadOutputCode

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r107_row = tl.arange($(rows))
    r107_col = tl.arange($(cols))
    r107_lane = tl.arange($(512))
    for r107_group in range($(8)) {
      r107_left = tl.load($(candidate_vcat_7_ptr) + (((((((r107_group % $(8)) * $(65536)) + (r107_row[:, None] * $(512)) + r107_lane[None, :]) / $(512)) % $(128)) * $(4096)) + ((((((r107_group % $(8)) * $(65536)) + (r107_row[:, None] * $(512)) + r107_lane[None, :]) / $(65536)) % $(8)) * $(512)) + ((((r107_group % $(8)) * $(65536)) + (r107_row[:, None] * $(512)) + r107_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r107_right = tl.load($(candidate_vto_copy_5_ptr) + (((((((r107_group % $(8)) * $(65536)) + (r107_lane[:, None] * $(128)) + r107_col[None, :]) / $(65536)) % $(8)) * $(131072)) + (((((r107_group % $(8)) * $(65536)) + (r107_lane[:, None] * $(128)) + r107_col[None, :]) % $(128)) * $(512)) + (((((r107_group % $(8)) * $(65536)) + (r107_lane[:, None] * $(128)) + r107_col[None, :]) / $(128)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r107_value = tl.dot(r107_left, r107_right)
      r107_value = r107_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_6_ptr) + ((r107_group * $(16384)) + (r107_row[:, None] * $(128)) + r107_col[None, :]), r107_value)
    }
  }

theorem source (shifted : Bool) :
    (code 128 128).surfaceBody = ((SourceLayout.candidateBody shifted).drop 569).take 4 := by
  cases shifted <;> rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++
      [.forRangeDyn "r107_group" (.constNat 0) (.constNat 8) (.constNat 1) (body rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r107_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r107_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r107_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem safePrepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start rows cols) s := by
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) (s.setReg "r107_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 524288≤b "candidate_vcat_7") (source1 : 1048576≤b "candidate_vto_copy_5") (out : 131072≤b "candidate_vbmm_6") :
    Safety.traceSafeList (model rest) b (body rows cols) (s.setReg "r107_group" .nat [] (fun _=>group)) := by
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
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

theorem stableAxes (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (work rest rows cols s group axes).val := by
  constructor <;> simp [work,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

private theorem value_head_off_first_lane (group column lane : Nat) (fitsColumn : column < 128)
    (fitsLane : lane < 512) :
    (group * 131072 + column * 512 + lane + 65536) / 512 % 256 ≠ 0 := by
  have divide : (group * 131072 + column * 512 + lane + 65536) / 512 =
      group * 256 + column + 128 := by omega
  rw [divide]
  omega

private def address {m n : Nat} (g : Nat) (i : TileIndex [m,n]) :=
  g * 16384 + i.1.val * 128 + i.2.1.val

private theorem injective_address (m n g : Nat) (columns : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem words (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Fin 8) (axes : Axes m n s) (colsFit : n ≤ 128)
    (left : CandidateOutputJoin.ObservedRows s)
    (right : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun j => bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [m,n]) (first : i.1.val = 0) :
    (work rest m n s g.val axes).val.mem "candidate_vbmm_6" (address g.val i) = bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_6" (address g.val) _ _ i (injective_address m n g.val colsFit)]
  try dsimp only
  have gh := g.isLt
  have ch : i.2.1.val < 128 := i.2.1.isLt.trans_le colsFit
  have lhs (l : Fin 512) :
      (let x := g.val%8*65536+i.1.val*512+l.val
       (s.mem "candidate_vcat_7" (x/512%128*4096+x/65536%8*512+x%512)).read .bf16) =
        store16 ScoreWitness.keyLatent := by
    let x := g.val%8*65536+i.1.val*512+l.val
    have lh := l.isLt
    change (s.mem "candidate_vcat_7" (x/512%128*4096+x/65536%8*512+x%512)).read .bf16 = _
    have same : x/512%128*4096+x/65536%8*512+x%512 = g.val * 512 + l.val := by
      dsimp only [x]
      rw [first]
      omega
    rw [same,left g l,read_bf]
  have rhs (l : Fin 512) :
      (let x := g.val%8*65536+l.val*128+i.2.1.val
       (s.mem "candidate_vto_copy_5" (x/65536%8*131072+x%128*512+x/128%512+65536)).read .bf16) =
        store16 plus16 := by
    let x := g.val%8*65536+l.val*128+i.2.1.val
    have lh := l.isLt
    change (s.mem "candidate_vto_copy_5" (x/65536%8*131072+x%128*512+x/128%512+65536)).read .bf16 = _
    have same : x/65536%8*131072+x%128*512+x/128%512+65536 =
        g.val * 131072 + i.2.1.val * 512 + l.val + 65536 := by dsimp only [x]; omega
    rw [same,right _ (by omega),read_bf]
    have off := value_head_off_first_lane g.val i.2.1.val l.val ch lh
    simp [off]
  apply zero_result rest
  intro l
  rw [lhs l,rhs l]
  exact ValueWords.latent_times_zero

private theorem frame (rest : Algebra Word) (s : State Word)
    (g : Nat) (axes : Axes 128 128 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_6" ∨ ∀ i : TileIndex [128,128], off ≠ address g i) :
    (work rest 128 128 s g axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_6" (address g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def FirstRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (lane : Fin 128),
    s.mem "candidate_vbmm_6" (g.val * 16384 + lane.val) = bf plus16

private structure Progress (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : Axes 128 128 a
  data : ∀ (head : Fin 8) (lane : Fin 128), head.val < g →
    a.mem "candidate_vbmm_6" (head.val * 16384 + lane.val) = bf plus16
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_6" ∨ 131072 ≤ off → a.mem r off = s.mem r off

attribute [local irreducible] prepare work in
theorem execute (rest : Algebra Word) (shifted : Bool) (b : RegionName → Nat) (s : State Word)
    (value : CandidateOutputJoin.ObservedRows s)
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576 (fun j =>
      bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (valueFit : 524288 ≤ b "candidate_vcat_7") (weightFit : 1048576 ≤ b "candidate_vto_copy_5")
    (outFit : 131072 ≤ b "candidate_vbmm_6") :
    ∃ t, Trace (model rest) b ((SourceLayout.candidateBody shifted).drop 569 |>.take 4) s t ∧ FirstRows t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_6" ∨ 131072 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 128 128 s
  have first : Trace (model rest) b (start 128 128) s a.val :=
    ⟨a.property,safePrepare rest 128 128 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have init : Progress s 0 a.val :=
    ⟨prepared rest 128 128 s,fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (z : State Word) (live : g < 8) (valid : Progress s g z) :
      ∃ t, Trace (model rest) b (body 128 128) (z.setReg "r107_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := work rest 128 128 z g valid.axes
    have traced : Trace (model rest) b (body 128 128) (z.setReg "r107_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property,safeWork rest 128 128 z g valid.axes b (Nat.le_refl _) (Nat.le_refl _) live valueFit weightFit outFit⟩
    have v : CandidateOutputJoin.ObservedRows z := fun h i =>
      (valid.frame "candidate_vcat_7" _ (Or.inl (by decide))).trans (value h i)
    have w := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm_6") weights
    refine ⟨t.val,traced,stableAxes rest 128 128 z g valid.axes,?_,?_⟩
    · intro head lane done
      by_cases before : head.val < g
      · have lh := lane.isLt
        have outside (i : TileIndex [128,128]) : head.val * 16384 + lane.val ≠ address g i := by
          unfold address
          omega
        exact (frame rest z g valid.axes "candidate_vbmm_6" _ (Or.inr outside)).trans (valid.data head lane before)
      · have current : head.val = g := by omega
        let i : TileIndex [128,128] := (0,lane,PUnit.unit)
        have matched : address g i = head.val * 16384 + lane.val := by simp [address,i,current]
        rw [← matched]
        exact words rest 128 128 z ⟨g,live⟩ valid.axes (Nat.le_refl _) v w i rfl
    · intro r off safe
      have away : r ≠ "candidate_vbmm_6" ∨ ∀ i : TileIndex [128,128], off ≠ address g i := by
        refine safe.imp_right (fun far i => ?_)
        have hr := i.1.isLt
        have hc := i.2.1.isLt
        unfold address
        omega
      exact (frame rest z g valid.axes r off away).trans (valid.frame r off safe)
  obtain ⟨t,tail,done⟩ := indexed_loop (model rest) b "r107_group" 8 (body 128 128)
    (Progress s) a.val init advance
  rw [← source shifted, split]
  exact ⟨t,first.concat tail,fun g l => done.data g l g.isLt,done.frame⟩


#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput

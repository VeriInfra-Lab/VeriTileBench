import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.RotaryDot52
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.PermutePair (Word)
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

def widthCandidate55 (n0 : Nat) (n1 : Nat) (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r52_row = tl.arange($(rows))
    r52_col = tl.arange($(cols))
    r52_lane = tl.arange($(64))
    for r52_group in range($(8)) {
      r52_left = tl.load($(candidate_vto_copy_20_ptr) + (((((((r52_group % $(8)) * $(n0)) + (r52_row[:, None] * $(64)) + r52_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r52_group % $(8)) * $(n0)) + (r52_row[:, None] * $(64)) + r52_lane[None, :]) / $(64)) % $(128)) * $(64)) + ((((r52_group % $(8)) * $(n0)) + (r52_row[:, None] * $(64)) + r52_lane[None, :]) % $(64))), dtype=tl.float32)
      r52_right = tl.load($(candidate_vto_copy_21_ptr) + ((((((r52_group % $(8)) * $(n0)) + (r52_lane[:, None] * $(128)) + r52_col[None, :]) % $(128)) * $(64)) + (((((r52_group % $(8)) * $(n0)) + (r52_lane[:, None] * $(128)) + r52_col[None, :]) / $(128)) % $(64))), dtype=tl.float32)
      r52_value = tl.dot(r52_left, r52_right)
      r52_value = r52_value.to(tl.float32)
      tl.store($(candidate_vbmm_1_ptr) + ((r52_group * $(n1)) + (r52_row[:, None] * $(128)) + r52_col[None, :]), r52_value)
    }
  }

theorem widthCandidate55_exact : (widthCandidate55 8192 16384 128 128).surfaceBody = ((Kernels.candidate.surfaceBody.drop 270).take 4) := rfl

def startCandidate55 (n0 : Nat) (n1 : Nat) (rows cols : Nat) := (widthCandidate55 n0 n1 rows cols).surfaceBody.take 3

def bodyCandidate55 (n0 : Nat) (n1 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate55 n0 n1 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate55 (n0 : Nat) (n1 : Nat) (rows cols : Nat) :
    (widthCandidate55 n0 n1 rows cols).surfaceBody = startCandidate55 n0 n1 rows cols ++
      [.forRangeDyn "r52_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate55 n0 n1 rows cols)] := rfl

structure AxesCandidate55 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r52_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r52_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r52_lane"=some (fun i=>i.1.val)

def prepareCandidate55 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate55 n0 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedCandidate55 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    AxesCandidate55 rows cols (prepareCandidate55 rest n0 n1 rows cols s).val := by
  constructor <;> simp [prepareCandidate55,State.setReg]

theorem safePrepareCandidate55 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate55 n0 n1 rows cols) s := by
  simp [startCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate55 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate55 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate55 n0 n1 rows cols) (s.setReg "r52_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate55 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate55 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 65536≤b "candidate_vto_copy_20") (source1 : 8192≤b "candidate_vto_copy_21") (out : 131072≤b "candidate_vbmm_1") (fixed_n0 : n0=8192) (fixed_n1 : n1=16384) :
    Safety.traceSafeList (model rest) b (bodyCandidate55 n0 n1 rows cols) (s.setReg "r52_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0,fixed_n1]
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

theorem stableAxesCandidate55 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate55 rows cols s) :
    AxesCandidate55 rows cols (workCandidate55 rest n0 n1 rows cols s group axes).val := by
  constructor <;> simp [workCandidate55,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def addressedCandidate55 {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*128+i.2.1.val

theorem injCandidate55 (rows cols stride group : Nat) (fit : cols≤128) :
    Function.Injective (@addressedCandidate55 rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold addressedCandidate55 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem wordsCandidate55 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat)
    (s : State Word) (group : Nat) (axes : AxesCandidate55 rows cols s)
    (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (left : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp zero32))
    (right : MemoryAs s "candidate_vto_copy_21" 8192 (fun _ => fp zero32))
    (fixed_n0 : n0 = 8192) (i : TileIndex [rows,cols]) :
    (workCandidate55 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_1"
        (addressedCandidate55 n1 group i) = fp zero32 := by
  simp only [workCandidate55]
  erw [State.scatter_readback "candidate_vbmm_1" (addressedCandidate55 n1 group) _ _ i
    (injCandidate55 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0,canonical_fp32_load]
  have lhs (l : Fin 64) :
      (let a := group%8*8192+i.1.val*64+l.val
       (s.mem "candidate_vto_copy_20" (a/8192%8*8192+a/64%128*64+a%64)).read .real) =
        store32 zero32 := by
    let a := group%8*8192+i.1.val*64+l.val
    change (s.mem "candidate_vto_copy_20" (a/8192%8*8192+a/64%128*64+a%64)).read .real = _
    rw [left _ (by omega),read_fp]
  have rhs (l : Fin 64) :
      (let a := group%8*8192+l.val*128+i.2.1.val
       (s.mem "candidate_vto_copy_21" (a%128*64+a/128%64)).read .real) = store32 zero32 := by
    let a := group%8*8192+l.val*128+i.2.1.val
    change (s.mem "candidate_vto_copy_21" (a%128*64+a/128%64)).read .real = _
    rw [right _ (by omega),read_fp]
  apply congrArg (Cell.mk .real)
  apply DotWords.zero_score rest (show 0 < 64 by decide)
  · exact lhs
  · exact rhs

theorem frameCandidate55 {rows cols : Nat} (rest : Algebra Word) (n0 n1 : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate55 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠addressedCandidate55 n1 g i) :
    (workCandidate55 rest n0 n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workCandidate55]
  exact State.scatter_frame "candidate_vbmm_1" (addressedCandidate55 n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure ScoreProgressCandidate55 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate55 128 128 a
  observed : MemoryAs a "candidate_vbmm_1" (g*16384) (fun _=>fp zero32)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate55 workCandidate55 in
theorem executeAt (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp zero32))
    (right : MemoryAs s "candidate_vto_copy_21" 8192 (fun _ => fp zero32))
    (leftFit : 65536≤b "candidate_vto_copy_20") (rightFit : 8192≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_1")
    (eq_n0 : n0=8192) (eq_n1 : n1=16384) :
    ∃ t, Trace (model rest) b (widthCandidate55 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 131072 (fun _=>fp zero32) := by
  let a := prepareCandidate55 rest n0 n1 128 128 s
  have first : Trace (model rest) b (startCandidate55 n0 n1 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate55 rest n0 n1 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate55; rfl
  have start : ScoreProgressCandidate55 s 0 a.val :=
    ⟨preparedCandidate55 rest n0 n1 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (valid : ScoreProgressCandidate55 s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r52_group" .nat [] (fun _=>g)) t ∧
        ScoreProgressCandidate55 s (g+1) t := by
    let t := workCandidate55 rest n0 n1 128 128 p g valid.axes
    have step : Trace (model rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r52_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate55 rest n0 n1 128 128 p g valid.axes b
        (by decide) (by decide) live leftFit rightFit outFit eq_n0 eq_n1⟩
    have pLeft := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_20" : RegionName) ≠ "candidate_vbmm_1") left
    have pRight := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_21" : RegionName) ≠ "candidate_vbmm_1") right
    refine ⟨t.val,step,stableAxesCandidate55 rest n0 n1 128 128 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off<g*16384
      · have away (i : TileIndex [128,128]) : off≠addressedCandidate55 n1 g i := by
          unfold addressedCandidate55
          rw [eq_n1]
          omega
        exact (frameCandidate55 rest n0 n1 p g valid.axes "candidate_vbmm_1" off (Or.inr away)).trans (valid.observed off previous)
      · let offWithin := off-g*16384
        have within : offWithin<16384 := by unfold offWithin; omega
        let i := VeriTile.Triton.FP.DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using VeriTile.Triton.FP.DenseTile.matrixIndex_offset 128 128 offWithin within
        have loc : addressedCandidate55 n1 g i=off := by
          unfold addressedCandidate55
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact wordsCandidate55 rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
          pLeft pRight eq_n0 i
    · intro r off outside
      have away : r≠"candidate_vbmm_1" ∨ ∀ i : TileIndex [128,128], off≠addressedCandidate55 n1 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold addressedCandidate55
        rw [eq_n1]
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (frameCandidate55 rest n0 n1 p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t,tail,finished⟩ := indexed_loop (model rest) b "r52_group" 8
    (bodyCandidate55 n0 n1 128 128) (ScoreProgressCandidate55 s) a.val start advance
  rw [splitCandidate55]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

theorem execute (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp zero32))
    (right : MemoryAs s "candidate_vto_copy_21" 8192 (fun _ => fp zero32))
    (leftFit : 65536≤b "candidate_vto_copy_20") (rightFit : 8192≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 270).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 131072 (fun _=>fp zero32) := by
  rw [←widthCandidate55_exact]
  exact executeAt rest b 8192 16384 s left right leftFit rightFit outFit rfl rfl

#axiomsClean widthCandidate55_exact
#axiomsClean wordsCandidate55
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.RotaryDot52

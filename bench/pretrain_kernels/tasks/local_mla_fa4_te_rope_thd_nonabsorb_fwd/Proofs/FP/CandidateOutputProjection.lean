import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputProjectionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateOutputProjection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd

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
  let candidate_vcat_9_ptr : RegionName := "candidate_vcat_9"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r98_row = tl.arange($(rows))
    r98_col = tl.arange($(cols))
    r98_lane = tl.arange($(1024))
    r98_left = tl.load($(candidate_vcat_9_ptr) + ((((((r98_row[:, None] * $(1024)) + r98_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((((((((r98_row[:, None] * $(1024)) + r98_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r98_row[:, None] * $(1024)) + r98_lane[None, :]) % $(1024))) / $(128)) % $(8)) * $(128)) + (((((((r98_row[:, None] * $(1024)) + r98_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r98_row[:, None] * $(1024)) + r98_lane[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r98_right = tl.load($(candidate_vto_copy_6_ptr) + (((r98_col[None, :] % $(512)) * $(1024)) + (r98_lane[:, None] % $(1024))), dtype=tl.bfloat16)
    r98_value = tl.dot(r98_left, r98_right)
    r98_value = r98_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r98_row[:, None] * $(512)) + r98_col[None, :]), r98_value)
  }

theorem source (shifted : Bool) :
    (code 128 512).surfaceBody = ((SourceLayout.candidateBody shifted).drop 502).take 8 := by
  cases shifted <;> rfl

def startCandidate76 (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCandidate76 (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem splitCandidate76 (rows cols : Nat) :
    (code rows cols).surfaceBody = startCandidate76 rows cols ++ bodyCandidate76 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate76 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r98_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r98_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r98_lane"=some (fun i=>i.1.val)

def prepareCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate76 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate76,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate76 rows cols (prepareCandidate76 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate76,State.setReg]

theorem safePrepareCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate76 rows cols) s := by
  simp [startCandidate76,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate76 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate76 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate76,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate76 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 131072≤b "candidate_vcat_9") (source1 : 524288≤b "candidate_vto_copy_6") (out : 65536≤b "candidate_vmm_3") :
    Safety.traceSafeList (model rest) b (bodyCandidate76 rows cols) s := by
  simp [bodyCandidate76,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def outputAddressCandidate76 {rows cols : Nat}  (i : TileIndex [rows,cols]) : Nat :=
   i.1.val*512+i.2.1.val

theorem outputInjectiveCandidate76 (rows cols : Nat)  (fit : cols≤512) :
    Function.Injective (@outputAddressCandidate76 rows cols ) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddressCandidate76 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWordsCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : AxesCandidate76 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤512)
    (left : CandidateOutputJoin.ObservedRows s) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun _=>bf plus16))
    (i : TileIndex [rows,cols]) (queryZero : i.1.val=0) :
    (workCandidate76 rest rows cols s  axes).val.mem "candidate_vmm_3" (outputAddressCandidate76  i)=bf plus16 := by
  simp only [workCandidate76]
  erw [State.scatter_readback "candidate_vmm_3" (outputAddressCandidate76 ) _ _ i (outputInjectiveCandidate76 rows cols  colsFit)]
  try dsimp only
  have a (l : Fin 1024) :
      (let x := i.1.val * 1024 + l.val
       (s.mem "candidate_vcat_9" (x / 1024 % 128 * 1024 +
        (x / 1024 % 128 * 1024 + l.val % 1024) / 128 % 8 * 128 +
        (x / 1024 % 128 * 1024 + l.val % 1024) % 128)).read .bf16) =
        store16 plus16 := by
    let x := i.1.val * 1024 + l.val
    have lane := l.isLt
    change (s.mem "candidate_vcat_9" (x / 1024 % 128 * 1024 +
        (x / 1024 % 128 * 1024 + l.val % 1024) / 128 % 8 * 128 +
        (x / 1024 % 128 * 1024 + l.val % 1024) % 128)).read .bf16 = _
    have same : x / 1024 % 128 * 1024 +
        (x / 1024 % 128 * 1024 + l.val % 1024) / 128 % 8 * 128 +
        (x / 1024 % 128 * 1024 + l.val % 1024) % 128 = l.val := by
      dsimp only [x]
      rw [queryZero]
      omega
    rw [same, left _ lane, read_bf]
  have b (l : Fin 1024) :
      (s.mem "candidate_vto_copy_6" (i.2.1.val%512*1024+l.val%1024)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply zero_result rest
  intro l
  dsimp only
  rw [a l,b l]
  exact zero_product

theorem outputFrameCandidate76 {rows cols : Nat} (rest : Algebra Word) (s : State Word)
    (axes : AxesCandidate76 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠outputAddressCandidate76  i) :
    (workCandidate76 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workCandidate76]
  exact State.scatter_frame "candidate_vmm_3" (outputAddressCandidate76 ) _ _ r off
    (outside.imp_right fun h i _ => h i) _

attribute [local irreducible] prepareCandidate76 workCandidate76 in
theorem runOutputCandidate76At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : CandidateOutputJoin.ObservedRows s) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun a=>bf plus16))
    (readLeft : 131072≤b "candidate_vcat_9") (readRight : 524288≤b "candidate_vto_copy_6") (write : 65536≤b "candidate_vmm_3") :
    ∃ t, Trace (model rest) b (code 128 512).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 65536≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_3" 0=bf plus16 := by
  let a := prepareCandidate76 rest 128 512 s
  let valid := preparedCandidate76 rest 128 512 s
  let t := workCandidate76 rest 128 512 a.val valid
  have firstRun : Trace (model rest) b (startCandidate76 128 512) s a.val :=
    ⟨a.property,safePrepareCandidate76 rest 128 512 s b⟩
  have ran : Trace (model rest) b (bodyCandidate76 128 512) a.val t.val :=
    ⟨t.property,safeWorkCandidate76 rest 128 512 a.val valid b (by decide) (by decide) readLeft readRight write⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate76; rfl
  have same : ∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 65536≤off → a.val.mem r off=s.mem r off :=
    fun r off _=>congrFun (congrFun mem r) off
  have l : CandidateOutputJoin.ObservedRows a.val := fun i live =>
    (same "candidate_vcat_9" i (Or.inl (by decide))).trans (left i live)
  have w := memory_preserve same (by decide : ("candidate_vto_copy_6" : RegionName) ≠ "candidate_vmm_3") right
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitCandidate76]
    exact firstRun.concat ran
  · intro r off outside
    have far : r≠"candidate_vmm_3" ∨ ∀ i : TileIndex [128,512], off≠outputAddressCandidate76 i := by
      refine outside.imp_right (fun h i => ?_)
      unfold outputAddressCandidate76
      have rFit := i.1.isLt
      have cFit := i.2.1.isLt
      omega
    exact (outputFrameCandidate76 rest a.val valid r off far).trans (same r off outside)
  · let i : TileIndex [128,512] := (0,0,PUnit.unit)
    have value := outputWordsCandidate76 rest 128 512 a.val valid (by decide) (by decide) l w i rfl
    have atZero : outputAddressCandidate76 i=0 := by
      change (0 : Nat)*512+0=0
      rfl
    rw [atZero] at value
    exact value

theorem execute (rest : Algebra Word) (shifted : Bool) (b : RegionName→Nat) (s : State Word)
    (left : CandidateOutputJoin.ObservedRows s) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun a=>bf plus16))
    (readLeft : 131072≤b "candidate_vcat_9") (readRight : 524288≤b "candidate_vto_copy_6") (write : 65536≤b "candidate_vmm_3") :
    ∃ t, Trace (model rest) b ((SourceLayout.candidateBody shifted).drop 502 |>.take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_3" ∨ 65536≤off → t.mem r off=s.mem r off) ∧
      t.mem "candidate_vmm_3" 0=bf plus16 := by
  rw [← source shifted]
  exact runOutputCandidate76At rest b s left right readLeft readRight write


#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateOutputProjection

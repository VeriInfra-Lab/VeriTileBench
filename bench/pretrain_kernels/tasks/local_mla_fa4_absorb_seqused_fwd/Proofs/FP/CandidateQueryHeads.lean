import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateQueryHeads

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r39_row = tl.arange($(rows))
    r39_col = tl.arange($(cols))
    r39_lane = tl.arange($(256))
    r39_left = tl.load($(candidate_vto_copy_19_ptr) + ((((((r39_row[:, None] * $(256)) + r39_lane[None, :]) / $(256)) % $(288)) * $(256)) + (((r39_row[:, None] * $(256)) + r39_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r39_right = tl.load($(candidate_vto_copy_2_ptr) + (((r39_col[None, :] % $(1536)) * $(256)) + (r39_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r39_value = tl.dot(r39_left, r39_right)
    r39_value = r39_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_1_ptr) + ((r39_row[:, None] * $(1536)) + r39_col[None, :]), r39_value)
  }

theorem source :
    (code 288 1536).surfaceBody = ((Kernels.candidate.surfaceBody).drop 197).take 8 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def dotCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++ dotCode rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r39_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r39_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r39_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def multiply (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (dotCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [dotCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem multiply_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤288) (colsFit : cols≤1536)
    (source0 : 73728≤b "candidate_vto_copy_19") (source1 : 393216≤b "candidate_vto_copy_2") (out : 442368≤b "candidate_vmm_1") :
    Safety.traceSafeList (model rest) b (dotCode rows cols) s := by
  simp [dotCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem address_injective (rows cols : Nat)  (fit : cols≤1536) :
    Function.Injective (fun j : TileIndex [rows,cols] =>  j.1.val*1536+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change  r.val*1536+c.val= r'.val*1536+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : Axes rows cols s) (rowsFit : rows≤288) (colsFit : cols≤1536)
    (inputs : MemoryAs s "candidate_vto_copy_19" 73728 (fun _=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_2" 393216
      (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16))) (i : TileIndex [rows,cols]) :
    (multiply rest rows cols s  axes).val.mem "candidate_vmm_1" ( i.1.val*1536+i.2.1.val)=
      bf (headLane Bool.true (decide (i.2.1.val%192=0))) := by
  simp only [multiply]
  erw [State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_1" (fun j=> j.1.val*1536+j.2.1.val)
    _ _ i (address_injective rows cols  colsFit)]
  try dsimp only
  have lhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_19" ((i.1.val*256+l.val)/256%288*256+l.val%256)).read .bf16=store16 one16 := by
    have r := i.1.isLt
    have lane := l.isLt
    rw [inputs _ (by omega),read_bf]
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_2" (i.2.1.val%1536*256+l.val%256)).read .bf16 =
        store16 (headLane Bool.true (decide (i.2.1.val%192=0 ∧ l.val=0))) := by
    have c := i.2.1.isLt
    have lane := l.isLt
    rw [weights _ (by omega),read_bf]
    have selection : ((i.2.1.val%1536*256+l.val%256)/256%192=0 ∧ (i.2.1.val%1536*256+l.val%256)%256=0) ↔
      i.2.1.val%192=0 ∧ l.val=0 := by
      omega
    by_cases h : i.2.1.val%192=0 ∧ l.val=0
    · have selected := selection.mpr h
      rw [if_pos selected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.true from decide_eq_true h]
      rfl
    · have unselected : ¬ ((i.2.1.val%1536*256+l.val%256)/256%192=0 ∧ (i.2.1.val%1536*256+l.val%256)%256=0) :=
        fun selected => h (selection.mp selected)
      rw [if_neg unselected,show decide (i.2.1.val%192=0 ∧ l.val=0)=Bool.false from decide_eq_false h]
      rfl
  apply head_projection_word rest (show 0<256 by decide) _ _ _ Bool.true
  · intro l
    simpa only using lhs l
  · simpa using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [nonzero,and_false] using rhs l

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (colsFit : cols≤1536) (rowsFit : rows≤288)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vmm_1" ∨ 442368≤off) :
    (multiply rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [multiply]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_1"
    (fun j=> j.1.val*1536+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*1536+j.2.1.val
      omega)) _

attribute [local irreducible] prepare multiply in
theorem execute (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_19" 73728 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16)))
    (leftFit : 73728≤b "candidate_vto_copy_19") (rightFit : 393216≤b "candidate_vto_copy_2")
    (resultFit : 442368≤b "candidate_vmm_1") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody).drop 197 |>.take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_1" ∨ 442368≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vmm_1" 442368 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  let a := prepare rest 288 1536 s
  let valid := axes_ready rest 288 1536 s
  let t := multiply rest 288 1536 a.val  valid
  have first : Trace (model rest) b (axesCode 288 1536) s a.val :=
    ⟨a.property,prepare_safe rest 288 1536 s b⟩
  have middle : Trace (model rest) b (dotCode 288 1536) a.val t.val :=
    ⟨t.property,multiply_safe rest 288 1536 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepare; rfl
  have newLeft : MemoryAs a.val "candidate_vto_copy_19" 73728 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←source,partition]
    exact first.concat (middle)
  · intro r off other
    exact (frame rest 288 1536 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1536) := bf (headLane Bool.true (decide (col.val%192=0)))
    have readback (i : TileIndex [288,1536]) := word_at rest 288 1536 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "candidate_vmm_1" t.val (by decide : 0<1536) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%1536%192=off%192 by omega] at observed
    exact observed

#axiomsClean source
#axiomsClean multiply_safe
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateQueryHeads

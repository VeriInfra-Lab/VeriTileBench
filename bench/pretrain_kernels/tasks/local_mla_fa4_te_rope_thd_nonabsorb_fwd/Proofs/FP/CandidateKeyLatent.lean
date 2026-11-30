import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyLatent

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
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  triton {
    r26_row = tl.arange($(rows))
    r26_col = tl.arange($(cols))
    r26_lane = tl.arange($(512))
    r26_left = tl.load($(input0_ptr) + ((((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r26_row[:, None] * $(512)) + r26_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r26_right = tl.load($(candidate_vto_copy_3_ptr) + (((r26_col[None, :] % $(320)) * $(512)) + (r26_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r26_value = tl.dot(r26_left, r26_right)
    r26_value = r26_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r26_row[:, None] * $(320)) + r26_col[None, :]), r26_value)
  }

theorem source (shifted : Bool) :
    (code 128 320).surfaceBody = ((SourceLayout.candidateBody shifted).drop 137).take 8 := by
  cases shifted <;> rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def dotCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++ dotCode rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r26_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r26_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r26_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤320)
    (source0 : 65536≤b "input0") (source1 : 163840≤b "candidate_vto_copy_3") (out : 40960≤b "candidate_vmm_2") :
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

theorem address_injective (rows cols : Nat) (fit : cols≤320) :
    Function.Injective (fun j : TileIndex [rows,cols] => j.1.val*320+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change r.val*320+c.val=r'.val*320+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

theorem word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows≤128) (colsFit : cols≤320)
    (inputs : MemoryAs s "input0" 65536 (fun a=>bf (tokens a)))
    (weights : MemoryAs s "candidate_vto_copy_3" 163840
      (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0))))) (i : TileIndex [rows,cols]) :
    (multiply rest rows cols s axes).val.mem "candidate_vmm_2" (i.1.val*320+i.2.1.val)=
      bf (initialLatent (decide (i.2.1.val<256))) := by
  simp only [multiply]
  refine (State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_2" (fun j=>j.1.val*320+j.2.1.val)
    _ _ i (address_injective rows cols colsFit)).trans ?_
  have lhs (l : Fin 512) :
      (s.mem "input0"
        (((i.1.val*512+l.val)/512%128)*512+
          l.val%512)).read .bf16 = store16 (if l.val=0 then one16 else plus16) := by
    have h := i.1.isLt
    have hl := l.isLt
    have source : (i.1.val * 512 + l.val) / 512 % 128 * 512 + l.val % 512 =
        i.1.val * 512 + l.val := by omega
    rw [source, inputs _ (by omega), read_bf, token_index _ _ hl]
  have rhs (l : Fin 512) :
      (s.mem "candidate_vto_copy_3" (i.2.1.val%320*512+l.val%512)).read .bf16 =
        store16 (initialLatent (decide (i.2.1.val<256 ∧ l.val=0))) := by
    have h := i.2.1.isLt
    have hl := l.isLt
    rw [Nat.mod_eq_of_lt (show i.2.1.val<320 by omega),Nat.mod_eq_of_lt hl,weights _ (by omega),read_bf]
    have hd : (i.2.1.val*512+l.val)/512=i.2.1.val := by omega
    simp only [hd,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hl,true_and]
  apply initial_projection_word rest (show 0<512 by decide)
  · constructor
    · dsimp only
      simpa using lhs (0 : Fin 512)
    · dsimp only
      simpa using rhs (0 : Fin 512)
  · intro l tail
    constructor
    · dsimp only
      simpa only [if_neg tail] using lhs l
    · dsimp only
      simpa only [tail,and_false] using rhs l

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (colsFit : cols≤320) (rowsFit : rows≤128)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vmm_2" ∨ 40960≤off) :
    (multiply rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [multiply]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_2"
    (fun j=> j.1.val*320+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*320+j.2.1.val
      omega)) _

attribute [local irreducible] prepare multiply in
theorem execute (rest : Algebra Word) (shifted : Bool) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "input0" 65536 (fun a=>bf (tokens a)))
    (weights : MemoryAs s "candidate_vto_copy_3" 163840 (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0)))))
    (leftFit : 65536≤b "input0") (rightFit : 163840≤b "candidate_vto_copy_3")
    (resultFit : 40960≤b "candidate_vmm_2") :
    ∃ t, Trace (model rest) b ((SourceLayout.candidateBody shifted).drop 137 |>.take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_2" ∨ 40960≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vmm_2" 40960 (fun a=>bf (initialLatent (decide (a%320<256)))) := by
  let a := prepare rest 128 320 s
  let valid := axes_ready rest 128 320 s
  let t := multiply rest 128 320 a.val  valid
  have first : Trace (model rest) b (axesCode 128 320) s a.val :=
    ⟨a.property,prepare_safe rest 128 320 s b⟩
  have middle : Trace (model rest) b (dotCode 128 320) a.val t.val :=
    ⟨t.property,multiply_safe rest 128 320 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepare; rfl
  have newLeft : MemoryAs a.val "input0" 65536 (fun a=>bf (tokens a)) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_3" 163840 (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0)))) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←source shifted,partition]
    exact first.concat (middle)
  · intro r off other
    exact (frame rest 128 320 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 320) := bf (initialLatent (decide (col.val<256)))
    have readback (i : TileIndex [128,320]) := word_at rest 128 320 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "candidate_vmm_2" t.val (by decide : 0<320) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed

    exact observed

#axiomsClean source
#axiomsClean multiply_safe
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyLatent

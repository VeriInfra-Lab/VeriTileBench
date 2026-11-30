import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

structure Layout where
  stem : String
  weights : RegionName
  result : RegionName

def originalLayout : Layout := ⟨"r30","vto_copy_3","vmm_2"⟩
def candidateLayout : Layout := ⟨"r28","candidate_vto_copy_3","candidate_vmm_2"⟩

def code (layout : Layout) (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr := layout.weights
  let vmm_ptr := layout.result
  muon_register_template [
    "r18_row" => layout.stem ++ "_row", "r18_col" => layout.stem ++ "_col",
    "r18_lane" => layout.stem ++ "_lane", "r18_left" => layout.stem ++ "_left",
    "r18_right" => layout.stem ++ "_right", "r18_value" => layout.stem ++ "_value"]
  (triton {
    r18_row = tl.arange($(rows))
    r18_col = tl.arange($(cols))
    r18_lane = tl.arange($(512))
    r18_left = tl.load($(input0_ptr) + ((((((r18_row[:, None] * $(512)) + r18_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r18_row[:, None] * $(512)) + r18_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r18_row[:, None] * $(512)) + r18_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r18_right = tl.load($(vto_copy_ptr) + (((r18_col[None, :] % $(320)) * $(512)) + (r18_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r18_value = tl.dot(r18_left, r18_right)
    r18_value = r18_value.to(tl.bfloat16)
    tl.store($(vmm_ptr) + ((r18_row[:, None] * $(320)) + r18_col[None, :]), r18_value)
  })

def indexCode (layout : Layout) (rows cols : Nat) := (code layout rows cols).surfaceBody.take 3

def dotCode (layout : Layout) (rows cols : Nat) := (code layout rows cols).surfaceBody.drop 3

theorem code_parts (layout : Layout) (rows cols : Nat) :
    (code layout rows cols).surfaceBody = indexCode layout rows cols ++ dotCode layout rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (layout : Layout) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] (layout.stem ++ "_row")=some (fun i=>i.1.val)
  col : s.regs .nat [cols] (layout.stem ++ "_col")=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] (layout.stem ++ "_lane")=some (fun i=>i.1.val)

def prepare (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (indexCode layout rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [indexCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem indexes (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes layout rows cols (prepare layout rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg,String.append_right_inj]

theorem prepare_safe (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (indexCode layout rows cols) s := by
  simp [indexCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def multiply (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes layout rows cols s) :
    {t : State Word // run (model rest) (dotCode layout rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [dotCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem multiply_safe (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes layout rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤320)
    (source0 : 131072≤b "input0") (source1 : 163840≤b layout.weights) (out : 81920≤b layout.result) :
    Safety.traceSafeList (model rest) b (dotCode layout rows cols) s := by
  simp [dotCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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


theorem word_at (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes layout rows cols s) (rowsFit : rows≤256) (colsFit : cols≤320)
    (inputs : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (weights : MemoryAs s layout.weights 163840
      (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0))))) (i : TileIndex [rows,cols]) :
    (multiply layout rest rows cols s axes).val.mem layout.result (i.1.val*320+i.2.1.val)=
      bf (initialLatent (decide (i.2.1.val<256))) := by
  simp only [multiply]
  refine (State.scatter_readback (shape:=[rows,cols]) layout.result (fun j=>j.1.val*320+j.2.1.val)
    _ _ i (injOriginal28 rows cols colsFit)).trans ?_
  have lhs (l : Fin 512) :
      (s.mem "input0"
        (((i.1.val*512+l.val)/65536%2)*65536+((i.1.val*512+l.val)/512%128)*512+
          l.val%512)).read .bf16 = store16 (if l.val=0 then one16 else plus16) := by
    have h := i.1.isLt
    have hl := l.isLt
    have offset : (i.1.val*512+l.val)%512=l.val%512 := by omega
    rw [← offset,reform_token _ _ (by omega) hl,inputs _ (by omega),read_bf,token_index _ _ hl]
  have rhs (l : Fin 512) :
      (s.mem layout.weights (i.2.1.val%320*512+l.val%512)).read .bf16 =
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

theorem multiply_frame (layout : Layout) (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes layout rows cols s) (colsFit : cols≤320) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠layout.result ∨ 81920≤off) :
    (multiply layout rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [multiply]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) layout.result
    (fun j=> j.1.val*320+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*320+j.2.1.val
      omega)) _

attribute [local irreducible] prepare multiply in
theorem execute (layout : Layout) (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (weights : MemoryAs s layout.weights 163840 (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0)))))
    (leftFit : 131072≤b "input0") (rightFit : 163840≤b layout.weights)
    (resultFit : 81920≤b layout.result) :
    ∃ t, Trace (model rest) b (code layout 256 320).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠layout.result ∨ 81920≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t layout.result 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) := by
  let a := prepare layout rest 256 320 s
  let valid := indexes layout rest 256 320 s
  let t := multiply layout rest 256 320 a.val  valid
  have first : Trace (model rest) b (indexCode layout 256 320) s a.val :=
    ⟨a.property,prepare_safe layout rest 256 320 s b⟩
  have middle : Trace (model rest) b (dotCode layout 256 320) a.val t.val :=
    ⟨t.property,multiply_safe layout rest 256 320 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepare; rfl
  have newLeft : MemoryAs a.val "input0" 131072 (fun a=>bf (tokens a)) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val layout.weights 163840 (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0)))) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [code_parts layout]
    exact first.concat (middle)
  · intro r off other
    exact (multiply_frame layout rest 256 320 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 320) := bf (initialLatent (decide (col.val<256)))
    have readback (i : TileIndex [256,320]) := word_at layout rest 256 320 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords layout.result t.val (by decide : 0<320) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed

    exact observed

#axiomsClean multiply_frame
#axiomsClean execute

theorem original_source :
    (code originalLayout 256 320).surfaceBody = (Kernels.original.surfaceBody.drop 156).take 8 := rfl

theorem candidate_source :
    (code candidateLayout 256 320).surfaceBody = (Kernels.candidate.surfaceBody.drop 147).take 8 := rfl

#axiomsClean original_source
#axiomsClean candidate_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyDot

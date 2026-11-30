import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceProject49
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def width (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vto_copy_19_ptr : RegionName := "vto_copy_19"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r49_row = tl.arange($(rows))
    r49_col = tl.arange($(cols))
    r49_lane = tl.arange($(512))
    for r49_group in range($(1)) {
      r49_left = tl.load($(vto_copy_19_ptr) + ((((((((((r49_row[:, None] * $(512)) + r49_lane[None, :]) / $(512)) % $(256)) * $(512)) + (((r49_row[:, None] * $(512)) + r49_lane[None, :]) % $(512))) / $(65536)) % $(2)) * $(65536)) + ((((((r49_row[:, None] * $(512)) + r49_lane[None, :]) / $(512)) % $(256)) % $(128)) * $(512)) + (((r49_row[:, None] * $(512)) + r49_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r49_right = tl.load($(vto_copy_5_ptr) + ((((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) / $(128)) % $(8)) * $(131072)) + ((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) % $(128)) * $(512)) + ((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) / $(1024)) % $(512))), dtype=tl.bfloat16)
      r49_value = tl.dot(r49_left, r49_right)
      r49_value = r49_value.to(tl.bfloat16)
      tl.store($(vbmm_ptr) + ((r49_group * $(262144)) + (r49_row[:, None] * $(1024)) + r49_col[None, :]), r49_value)
    }
  }

theorem source_exact : (width 256 1024).surfaceBody = (Kernels.original.surfaceBody.drop 256).take 4 := rfl

def start (rows cols : Nat) := (width rows cols).surfaceBody.take 3

def body (rows cols : Nat) : List ComputeStmt :=
  match ((width rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem split (rows cols : Nat) :
    (width rows cols).surfaceBody = start rows cols ++
      [.forRangeDyn "r49_group" (.constNat 0) (.constNat 1) (.constNat 1) (body rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r49_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r49_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r49_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start,width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
  simp [start,width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) (s.setReg "r49_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 131072≤b "vto_copy_19") (source1 : 1048576≤b "vto_copy_5") (out : 262144≤b "vbmm") :
    Safety.traceSafeList (model rest) b (body rows cols) (s.setReg "r49_group" .nat [] (fun _=>group)) := by
  simp [body,width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

def outputWord (a : Nat) : FP.Value .bf16 :=
  if a % 128 = 0 then positiveInf16 else plus16

theorem words (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (inputs : MemoryAs s "vto_copy_19" 131072 (fun _ => bf queryWord))
    (weights : MemoryAs s "vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then keyWord else plus16)))
    (i : TileIndex [rows,cols]) :
    (work rest rows cols s 0 axes).val.mem "vbmm" (i.1.val * 1024 + i.2.1.val) =
      bf (outputWord i.2.1.val) := by
  simp only [work,Nat.zero_mul,Nat.zero_add]
  erw [State.scatter_readback (shape := [rows,cols]) "vbmm"
    (fun j => j.1.val * 1024 + j.2.1.val) _ _ i (by
      intro x y h
      have hx := x.2.1.isLt
      have hy := y.2.1.isLt
      dsimp only at h
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _)))]
  have rowFit := i.1.isLt.trans_le rowsFit
  have colFit := i.2.1.isLt.trans_le colsFit
  let left (row : Nat) (l : Fin 512) :=
    (((row * 512 + l.val) / 512 % 256 * 512 + l.val % 512) /
      65536 % 2 * 65536 + (row * 512 + l.val) / 512 % 128 * 512 +
      l.val % 512)
  let right (col : Nat) (l : Fin 512) :=
    ((l.val * 1024 + col) / 128 % 8 * 131072 +
      (l.val * 1024 + col) % 128 * 512 + (l.val * 1024 + col) / 1024 % 512)
  let leftValues : Values Word .bf16 [rows,512] := fun x =>
    (s.mem "vto_copy_19" (left x.1.val x.2.1)).read .bf16
  let rightValues : Values Word .bf16 [512,cols] := fun x =>
    (s.mem "vto_copy_5" (right x.2.1.val x.1)).read .bf16
  change Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (arithmetic rest))
      .bf16 .bf16 [] leftValues rightValues i)) = _
  have leftWord (l : Fin 512) : (s.mem "vto_copy_19" (left i.1.val l)).read .bf16 = store16 queryWord := by
    have laneFit := l.isLt
    have inside : left i.1.val l < 131072 := by dsimp only [left]; omega
    rw [inputs _ inside, read_bf]
  have rightAddress (l : Fin 512) : right i.2.1.val l =
      i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val := by
    have laneFit := l.isLt
    dsimp only [right]
    omega
  have rightWord (l : Fin 512) : (s.mem "vto_copy_5" (right i.2.1.val l)).read .bf16 =
       store16 (if i.2.1.val % 128 = 0 ∧ l.val = 0 then keyWord else plus16) := by
    have laneFit := l.isLt
    have inside : i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val < 1048576 := by omega
    rw [rightAddress,weights _ inside,read_bf]
    have selected : ((i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val) / 512 % 256 = 0 ∧ (i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val) % 512 = 0) ↔ i.2.1.val % 128 = 0 ∧ l.val = 0 := by omega
    simp only [selected]
  by_cases column : i.2.1.val % 128 = 0
  · rw [outputWord, if_pos column]
    apply FPWitness.projected_key rest (show 0 < 512 by decide) leftValues rightValues i
    · exact leftWord
    · simpa only [column, Fin.val_mk, and_self, if_true] using rightWord (0 : Fin 512)
    · intro l nonzero
      simpa only [nonzero, and_false, if_false] using rightWord l
  · rw [outputWord, if_neg column]
    apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 rest (show 0 < 512 by decide) leftValues rightValues i
    intro l
    change FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem "vto_copy_19" (left i.1.val l)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "vto_copy_5" (right i.2.1.val l)).read .bf16).bf) = _
    rw [leftWord, rightWord, if_neg (fun both => column both.1)]
    exact WitnessValueWords.latent_times_zero

theorem matrixFrame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (colsFit : cols≤1024) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vbmm" ∨ 262144≤off) :
    (work rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [work]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vbmm"
    (fun j=>0*262144+ j.1.val*1024+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*262144+ j.1.val*1024+j.2.1.val
      omega)) _

attribute [local irreducible] prepare work in
private theorem executeWordsAt (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "vto_copy_19" 131072 (fun _ => bf queryWord))
    (weights : MemoryAs s "vto_copy_5" 1048576 (fun a=>bf (if a/512%256=0 ∧ a%512=0 then keyWord else plus16)))
    (leftFit : 131072≤b "vto_copy_19") (rightFit : 1048576≤b "vto_copy_5")
    (resultFit : 262144≤b "vbmm") :
    ∃ t, Trace (model rest) b (width rows 1024).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vbmm" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vbmm" (rows * 1024) (fun a=>bf (outputWord a)) := by
  let a := prepare rest rows 1024 s
  let valid := prepared rest rows 1024 s
  let t := work rest rows 1024 a.val 0 valid
  have first : Trace (model rest) b (start rows 1024) s a.val :=
    ⟨a.property,safePrepare rest rows 1024 s b⟩
  have middle : Trace (model rest) b (body rows 1024) (a.val.setReg "r49_group" .nat [] (fun _=>0)) t.val :=
    ⟨t.property,safeWork rest rows 1024 a.val 0 valid b
      rowsFit (Nat.le_refl _) (by decide) leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepare; rfl
  have newLeft : MemoryAs a.val "vto_copy_19" 131072 (fun _ => bf queryWord) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "vto_copy_5" 1048576 (fun a=>bf (if a/512%256=0 ∧ a%512=0 then keyWord else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [split]
    exact first.concat (single_loop (model rest) b "r49_group" _ _ _ middle)
  · intro r off other
    exact (matrixFrame rest rows 1024 a.val valid (Nat.le_refl _) rowsFit r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1024) := bf (outputWord col.val)
    have readback (i : TileIndex [rows,1024]) := words rest rows 1024 a.val valid
          rowsFit (Nat.le_refl _) newLeft newRight i
    have flat := flattenWords (rows := rows) "vbmm" t.val (by decide : 0<1024) v (by
      intro i
      have observed := readback i
      exact observed)
    intro off inside
    have observed := flat off inside
    dsimp only [v, outputWord] at observed ⊢
    rw [show off%1024%128=off%128 by omega] at observed
    exact observed

theorem executeWords (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "vto_copy_19" 131072 (fun _ => bf queryWord))
    (weights : MemoryAs s "vto_copy_5" 1048576 (fun a=>bf (if a/512%256=0 ∧ a%512=0 then keyWord else plus16)))
    (leftFit : 131072≤b "vto_copy_19") (rightFit : 1048576≤b "vto_copy_5")
    (resultFit : 262144≤b "vbmm") :
    ∃ t, Trace (model rest) b ((Kernels.original.surfaceBody.drop 256).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vbmm" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vbmm" 262144 (fun a=>bf (outputWord a)) := by
  rw [← source_exact]
  exact executeWordsAt rest b s 256 (Nat.le_refl _) inputs weights leftFit rightFit resultFit

#axiomsClean executeWords
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceProject49

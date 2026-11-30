import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.GradientAddresses
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.GradientCandidate
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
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

def code (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  triton {
    r80_row = tl.arange($(rows))
    r80_col = tl.arange($(cols))
    r80_lane = tl.arange($(256))
    r80_left = tl.load($(input1_ptr) + ((((((r80_lane[None, :] * $(512)) + r80_row[:, None]) / $(65536)) % $(2)) * $(65536)) + (((((r80_lane[None, :] * $(512)) + r80_row[:, None]) / $(512)) % $(128)) * $(512)) + (((r80_lane[None, :] * $(512)) + r80_row[:, None]) % $(512))), dtype=tl.bfloat16)
    r80_right = tl.load($(candidate_vbmm_3_ptr) + ((((((((((r80_lane[:, None] * $(1024)) + r80_col[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r80_lane[:, None] * $(1024)) + r80_col[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r80_lane[:, None] * $(1024)) + r80_col[None, :]) % $(1024))) / $(128)) % $(8)) * $(32768)) + (((((r80_lane[:, None] * $(1024)) + r80_col[None, :]) / $(131072)) % $(2)) * $(16384)) + (((((r80_lane[:, None] * $(1024)) + r80_col[None, :]) / $(1024)) % $(128)) * $(128)) + (((((((r80_lane[:, None] * $(1024)) + r80_col[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r80_lane[:, None] * $(1024)) + r80_col[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r80_lane[:, None] * $(1024)) + r80_col[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r80_value = tl.dot(r80_left, r80_right)
    r80_value = r80_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_8_ptr) + ((r80_row[:, None] * $(1024)) + r80_col[None, :]), r80_value)
  }

theorem code_exact :
    (code 512 1024).surfaceBody = (Kernels.candidate.surfaceBody.drop 425).take 8 := rfl

#axiomsClean code_exact

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r80_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r80_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r80_lane"=some (fun i=>i.1.val)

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

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start rows cols) s := by
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem body_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤512) (colsFit : cols≤1024)
    (source0 : 131072≤b "input1") (source1 : 262144≤b "candidate_vbmm_3") (out : 524288≤b "candidate_vmm_8") :
    Safety.traceSafeList (model rest) b (body rows cols) s := by
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  repeat' constructor
  case left =>
    intro row lane
    have rb := row.isLt
    have lb := lane.isLt
    refine Nat.lt_of_lt_of_le ?_ source0
    omega
  case right.left =>
    intro lane col
    refine Nat.lt_of_lt_of_le ?_ source1
    omega
  case right.right =>
    intro row col
    have rb := row.isLt
    have cb := col.isLt
    refine Nat.lt_of_lt_of_le ?_ out
    omega

#axiomsClean body_safe

private theorem scatter_address {rows cols : Nat} (columns : cols ≤ 1024) :
    Function.Injective (fun i : TileIndex [rows,cols] => i.1.val * 1024 + i.2.1.val) := by
  intro x y same
  change x.1.val * 1024 + x.2.1.val = y.1.val * 1024 + y.2.1.val at same
  have xc := x.2.1.isLt
  have yc := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem first_word (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (columns : cols ≤ 1024)
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (attention : ∀ lane : Fin 256, s.mem "candidate_vbmm_3" (lane.val * 128) = bf plus16)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstCol : i.2.1.val = 0) :
    (evaluate rest rows cols s axes).val.mem "candidate_vmm_8" (i.1.val * 1024 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "candidate_vmm_8" (fun j : TileIndex [rows,cols] =>
    j.1.val * 1024 + j.2.1.val) _ _ i (scatter_address columns)]
  have left (lane : Fin 256) :
      (s.mem "input1" (GradientAddresses.upstream lane.val i.1.val)).read .bf16 = store16 plus16 := by
    rw [upstream _ (GradientAddresses.upstream_bound _ _ lane.isLt (by omega)), read_bf]
  have right (lane : Fin 256) :
      (s.mem "candidate_vbmm_3" (GradientAddresses.candidate lane.val i.2.1.val)).read .bf16 =
        store16 plus16 := by
    rw [firstCol, GradientAddresses.candidate_cell_zero _ lane.isLt, attention, read_bf]
  apply GradientWords.candidate_gradient (k := 256) rest _ _ i
  · exact left
  · exact right

attribute [local irreducible] prepare evaluate in
private theorem run_observed_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (b : RegionName → Nat) (rowsFit : rows ≤ 512) (colsFit : cols ≤ 1024)
    (rowsPos : 0 < rows) (colsPos : 0 < cols)
    (readLeft : 131072 ≤ b "input1") (readRight : 262144 ≤ b "candidate_vbmm_3") (out : 524288 ≤ b "candidate_vmm_8")
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (attention : ∀ lane : Fin 256, s.mem "candidate_vbmm_3" (lane.val * 128) = bf plus16) :
    ∃ t, Trace (model rest) b (code rows cols).surfaceBody s t ∧ t.mem "candidate_vmm_8" 0 = bf plus16 := by
  let a := prepare rest rows cols s
  let valid := prepared rest rows cols s
  let t := evaluate rest rows cols a.val valid
  have splitHead : Trace (model rest) b (start rows cols) s a.val :=
    ⟨a.property, prepare_safe rest rows cols s b⟩
  have splitTail : Trace (model rest) b (body rows cols) a.val t.val :=
    ⟨t.property, body_safe rest rows cols a.val valid b rowsFit colsFit readLeft readRight out⟩
  have unchanged : a.val.mem = s.mem := by unfold a prepare; rfl
  have upstream' : MemoryAs a.val "input1" 131072 (fun _ => bf plus16) := by
    intro offset inside
    rw [unchanged]
    exact upstream offset inside
  have attention' (lane : Fin 256) : a.val.mem "candidate_vbmm_3" (lane.val * 128) = bf plus16 := by
    rw [unchanged]
    exact attention lane
  let i : TileIndex [rows,cols] := (⟨0,rowsPos⟩,⟨0,colsPos⟩,PUnit.unit)
  rw [partition]
  exact ⟨t.val, splitHead.concat splitTail,
    first_word rest rows cols a.val valid colsFit upstream' attention' i rfl rfl⟩

theorem execute_observed (rest : Algebra Word) (s : State Word) (b : RegionName → Nat)
    (readLeft : 131072 ≤ b "input1") (readRight : 262144 ≤ b "candidate_vbmm_3") (out : 524288 ≤ b "candidate_vmm_8")
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (attention : ∀ lane : Fin 256, s.mem "candidate_vbmm_3" (lane.val * 128) = bf plus16) :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 425).take 8) s t ∧
      t.mem "candidate_vmm_8" 0 = bf plus16 := by
  rw [← code_exact]
  exact run_observed_at rest 512 1024 s b (Nat.le_refl _) (Nat.le_refl _)
    (by decide) (by decide) readLeft readRight out upstream attention

#axiomsClean execute_observed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.GradientCandidate

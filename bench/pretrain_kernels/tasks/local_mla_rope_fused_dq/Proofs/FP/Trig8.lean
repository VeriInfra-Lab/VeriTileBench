import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal8 (rows : Nat) : ComputeKernel :=
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcos_1_ptr : RegionName := "vcos_1"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = tl.cos(tl.load($(vcat_2_ptr) + ((((r8_z / $(8)) % $(128)) * $(8)) + (r8_z % $(8))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(vcos_1_ptr) + r8_z, r8_value)
  }

theorem widthOriginal8_exact : widthOriginal8 1024=original8 := rfl

def runOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1024≤b "vcat_2") (fit : rows≤1024) (out : rows≤b "vcos_1") :
    Safety.traceSafeList (model rest) b (widthOriginal8 rows).surfaceBody s := by
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcos_1" ∨ rows ≤ i) :
    (runOriginal8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal8]
  exact DenseRoundtrip.dense_frame rows "vcos_1" _ _ r i outside

#axiomsClean safeOriginal8
#axiomsClean frameOriginal8

def widthCandidate7 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vcos_ptr : RegionName := "candidate_vcos"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.cos(tl.load($(candidate_vcat_ptr) + ((((r7_z / $(8)) % $(128)) * $(8)) + (r7_z % $(8))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(candidate_vcos_ptr) + r7_z, r7_value)
  }

theorem widthCandidate7_exact : widthCandidate7 1024=candidate7 := rfl

def runCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1024≤b "candidate_vcat") (fit : rows≤1024) (out : rows≤b "candidate_vcos") :
    Safety.traceSafeList (model rest) b (widthCandidate7 rows).surfaceBody s := by
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcos" ∨ rows ≤ i) :
    (runCandidate7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate7]
  exact DenseRoundtrip.dense_frame rows "candidate_vcos" _ _ r i outside

#axiomsClean safeCandidate7
#axiomsClean frameCandidate7


theorem balanced8 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤1024) (same : ∀ off, off<1024 → s.mem "vcat_2" off=t.mem "candidate_vcat" off) (j : Fin rows) :
    (runOriginal8 rest rows s).val.mem "vcos_1" j.val =
      (runCandidate7 rest rows t).val.mem "candidate_vcos" j.val := by
  simp only [runOriginal8,runCandidate7]
  rw [PointwiseScratch.dense_at rows "vcos_1" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vcos" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal8 runCandidate7 in
theorem paired8At (rest : Algebra Word) (rows : Nat) (fit : rows≤1024)
    (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vcat_2") (srcB : 1024≤b "candidate_vcat")
    (dstA : rows≤b "vcos_1") (dstB : rows≤b "candidate_vcos") (same : ∀ off, off<1024 → s.mem "vcat_2" off=t.mem "candidate_vcat" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal8 rows).surfaceBody
      (widthCandidate7 rows).surfaceBody ⟨"vcos_1","candidate_vcos",rows⟩ s t x y := by
  let a := runOriginal8 rest rows s
  let z := runCandidate7 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal8 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate7 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced8 rest rows s t fit same ⟨j,h⟩),
    frameOriginal8 rest rows s,frameCandidate7 rest rows t⟩

theorem paired8 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vcat_2") (srcB : 1024≤b "candidate_vcat")
    (dstA : 1024≤b "vcos_1") (dstB : 1024≤b "candidate_vcos") (same : ∀ off, off<1024 → s.mem "vcat_2" off=t.mem "candidate_vcat" off) :
    ∃ x y, StageResult (model rest) b original8.surfaceBody candidate7.surfaceBody
      ⟨"vcos_1","candidate_vcos",1024⟩ s t x y := by
  rw [←widthOriginal8_exact,←widthCandidate7_exact]
  exact paired8At rest 1024 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired8

end
end VeriTile.Triton.FP.MLARotary.Prefix

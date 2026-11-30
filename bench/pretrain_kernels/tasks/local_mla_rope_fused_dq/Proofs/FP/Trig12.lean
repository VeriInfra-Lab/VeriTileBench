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

def widthOriginal12 (rows : Nat) : ComputeKernel :=
  let vmul_5_ptr : RegionName := "vmul_5"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = tl.load($(vmul_5_ptr) + ((((r12_z / $(8)) % $(128)) * $(8)) + (r12_z % $(8))), dtype=tl.float32)
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(vto_copy_5_ptr) + r12_z, r12_value)
  }

theorem widthOriginal12_exact : widthOriginal12 1024=original12 := rfl

def runOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1024≤b "vmul_5") (fit : rows≤1024) (out : rows≤b "vto_copy_5") :
    Safety.traceSafeList (model rest) b (widthOriginal12 rows).surfaceBody s := by
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_5" ∨ rows ≤ i) :
    (runOriginal12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal12]
  exact DenseRoundtrip.dense_frame rows "vto_copy_5" _ _ r i outside

#axiomsClean safeOriginal12
#axiomsClean frameOriginal12

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.load($(candidate_vmul_2_ptr) + ((((r9_z / $(8)) % $(128)) * $(8)) + (r9_z % $(8))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vto_copy_1_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 1024=candidate9 := rfl

def runCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1024≤b "candidate_vmul_2") (fit : rows≤1024) (out : rows≤b "candidate_vto_copy_1") :
    Safety.traceSafeList (model rest) b (widthCandidate9 rows).surfaceBody s := by
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_1" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_1" _ _ r i outside

#axiomsClean safeCandidate9
#axiomsClean frameCandidate9


theorem balanced12 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤1024) (same : ∀ off, off<1024 → s.mem "vmul_5" off=t.mem "candidate_vmul_2" off) (j : Fin rows) :
    (runOriginal12 rest rows s).val.mem "vto_copy_5" j.val =
      (runCandidate9 rest rows t).val.mem "candidate_vto_copy_1" j.val := by
  simp only [runOriginal12,runCandidate9]
  rw [PointwiseScratch.dense_at rows "vto_copy_5" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vto_copy_1" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal12 runCandidate9 in
theorem paired12At (rest : Algebra Word) (rows : Nat) (fit : rows≤1024)
    (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vmul_5") (srcB : 1024≤b "candidate_vmul_2")
    (dstA : rows≤b "vto_copy_5") (dstB : rows≤b "candidate_vto_copy_1") (same : ∀ off, off<1024 → s.mem "vmul_5" off=t.mem "candidate_vmul_2" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal12 rows).surfaceBody
      (widthCandidate9 rows).surfaceBody ⟨"vto_copy_5","candidate_vto_copy_1",rows⟩ s t x y := by
  let a := runOriginal12 rest rows s
  let z := runCandidate9 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal12 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate9 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced12 rest rows s t fit same ⟨j,h⟩),
    frameOriginal12 rest rows s,frameCandidate9 rest rows t⟩

theorem paired12 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vmul_5") (srcB : 1024≤b "candidate_vmul_2")
    (dstA : 1024≤b "vto_copy_5") (dstB : 1024≤b "candidate_vto_copy_1") (same : ∀ off, off<1024 → s.mem "vmul_5" off=t.mem "candidate_vmul_2" off) :
    ∃ x y, StageResult (model rest) b original12.surfaceBody candidate9.surfaceBody
      ⟨"vto_copy_5","candidate_vto_copy_1",1024⟩ s t x y := by
  rw [←widthOriginal12_exact,←widthCandidate9_exact]
  exact paired12At rest 1024 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired12

end
end VeriTile.Triton.FP.MLARotary.Prefix

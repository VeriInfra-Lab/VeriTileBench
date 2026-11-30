import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal13 (rows : Nat) : ComputeKernel :=
  let vmul_4_ptr : RegionName := "vmul_4"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = tl.load($(vmul_4_ptr) + ((((r13_z / $(128)) % $(128)) * $(128)) + (r13_z % $(128))), dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(vto_copy_4_ptr) + r13_z, r13_value)
  }

theorem widthOriginal13_exact : widthOriginal13 16384=original13 := rfl

def runOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vmul_4") (fit : rows≤16384) (out : rows≤b "vto_copy_4") :
    Safety.traceSafeList (model rest) b (widthOriginal13 rows).surfaceBody s := by
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_4" ∨ rows ≤ i) :
    (runOriginal13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal13]
  exact DenseRoundtrip.dense_frame rows "vto_copy_4" _ _ r i outside

#axiomsClean safeOriginal13
#axiomsClean frameOriginal13

def widthCandidate12 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = tl.load($(candidate_vmul_4_ptr) + ((((r12_z / $(128)) % $(128)) * $(128)) + (r12_z % $(128))), dtype=tl.float32)
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(candidate_vto_copy_3_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 16384=candidate12 := rfl

def runCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vmul_4") (fit : rows≤16384) (out : rows≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_3" ∨ rows ≤ i) :
    (runCandidate12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_3" _ _ r i outside

#axiomsClean safeCandidate12
#axiomsClean frameCandidate12


theorem balanced13 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤16384) (same : ∀ off, off<16384 → s.mem "vmul_4" off=t.mem "candidate_vmul_4" off) (j : Fin rows) :
    (runOriginal13 rest rows s).val.mem "vto_copy_4" j.val =
      (runCandidate12 rest rows t).val.mem "candidate_vto_copy_3" j.val := by
  simp only [runOriginal13,runCandidate12]
  rw [PointwiseScratch.dense_at rows "vto_copy_4" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vto_copy_3" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal13 runCandidate12 in
theorem paired13At (rest : Algebra Word) (rows : Nat) (fit : rows≤16384)
    (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vmul_4") (srcB : 16384≤b "candidate_vmul_4")
    (dstA : rows≤b "vto_copy_4") (dstB : rows≤b "candidate_vto_copy_3") (same : ∀ off, off<16384 → s.mem "vmul_4" off=t.mem "candidate_vmul_4" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal13 rows).surfaceBody
      (widthCandidate12 rows).surfaceBody ⟨"vto_copy_4","candidate_vto_copy_3",rows⟩ s t x y := by
  let a := runOriginal13 rest rows s
  let z := runCandidate12 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal13 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate12 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced13 rest rows s t fit same ⟨j,h⟩),
    frameOriginal13 rest rows s,frameCandidate12 rest rows t⟩

theorem paired13 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vmul_4") (srcB : 16384≤b "candidate_vmul_4")
    (dstA : 16384≤b "vto_copy_4") (dstB : 16384≤b "candidate_vto_copy_3") (same : ∀ off, off<16384 → s.mem "vmul_4" off=t.mem "candidate_vmul_4" off) :
    ∃ x y, StageResult (model rest) b original13.surfaceBody candidate12.surfaceBody
      ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ s t x y := by
  rw [←widthOriginal13_exact,←widthCandidate12_exact]
  exact paired13At rest 16384 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired13

end
end VeriTile.Triton.FP.RopeLayout.Forward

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

def widthOriginal10 (rows : Nat) : ComputeKernel :=
  let vcat_1_ptr : RegionName := "vcat_1"
  let vsin_ptr : RegionName := "vsin"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = tl.sin(tl.load($(vcat_1_ptr) + ((((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(vsin_ptr) + r10_z, r10_value)
  }

theorem widthOriginal10_exact : widthOriginal10 16384=original10 := rfl

def runOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vcat_1") (fit : rows≤16384) (out : rows≤b "vsin") :
    Safety.traceSafeList (model rest) b (widthOriginal10 rows).surfaceBody s := by
  simp [widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsin" ∨ rows ≤ i) :
    (runOriginal10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal10]
  exact DenseRoundtrip.dense_frame rows "vsin" _ _ r i outside

#axiomsClean safeOriginal10
#axiomsClean frameOriginal10

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vsin_ptr : RegionName := "candidate_vsin"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.sin(tl.load($(candidate_vcat_ptr) + ((((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32))
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vsin_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 16384=candidate9 := rfl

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
    (lower0 : 16384≤b "candidate_vcat") (fit : rows≤16384) (out : rows≤b "candidate_vsin") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsin" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vsin" _ _ r i outside

#axiomsClean safeCandidate9
#axiomsClean frameCandidate9


theorem balanced10 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤16384) (same : ∀ off, off<16384 → s.mem "vcat_1" off=t.mem "candidate_vcat" off) (j : Fin rows) :
    (runOriginal10 rest rows s).val.mem "vsin" j.val =
      (runCandidate9 rest rows t).val.mem "candidate_vsin" j.val := by
  simp only [runOriginal10,runCandidate9]
  rw [PointwiseScratch.dense_at rows "vsin" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vsin" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal10 runCandidate9 in
theorem paired10At (rest : Algebra Word) (rows : Nat) (fit : rows≤16384)
    (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vcat_1") (srcB : 16384≤b "candidate_vcat")
    (dstA : rows≤b "vsin") (dstB : rows≤b "candidate_vsin") (same : ∀ off, off<16384 → s.mem "vcat_1" off=t.mem "candidate_vcat" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal10 rows).surfaceBody
      (widthCandidate9 rows).surfaceBody ⟨"vsin","candidate_vsin",rows⟩ s t x y := by
  let a := runOriginal10 rest rows s
  let z := runCandidate9 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal10 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate9 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced10 rest rows s t fit same ⟨j,h⟩),
    frameOriginal10 rest rows s,frameCandidate9 rest rows t⟩

theorem paired10 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vcat_1") (srcB : 16384≤b "candidate_vcat")
    (dstA : 16384≤b "vsin") (dstB : 16384≤b "candidate_vsin") (same : ∀ off, off<16384 → s.mem "vcat_1" off=t.mem "candidate_vcat" off) :
    ∃ x y, StageResult (model rest) b original10.surfaceBody candidate9.surfaceBody
      ⟨"vsin","candidate_vsin",16384⟩ s t x y := by
  rw [←widthOriginal10_exact,←widthCandidate9_exact]
  exact paired10At rest 16384 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired10

end
end VeriTile.Triton.FP.RopeLayout.Forward

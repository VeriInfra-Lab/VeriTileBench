import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def address0 (pageWidth blockWidth laneWidth offset : Nat) : Nat :=
  let base := offset / pageWidth % 2 * pageWidth + offset / blockWidth % 4096 * blockWidth
  let laneOffset := base + offset % blockWidth
  base + laneOffset / laneWidth % 4 * laneWidth + laneOffset % laneWidth

theorem address0_bound (offset : Nat) :
    address0 33554432 8192 2048 offset < 67108864 := by
  unfold address0
  dsimp only
  omega

def shapeOriginal0 (rows pageWidth blockWidth laneWidth : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r0_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (((((((r0_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r0_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r0_z % $(blockWidth))) / $(laneWidth)) % $(4)) * $(laneWidth)) + (((((r0_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r0_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r0_z % $(blockWidth))) % $(laneWidth))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

abbrev widthOriginal0 (rows : Nat) : ComputeKernel :=
  shapeOriginal0 rows 33554432 8192 2048

theorem widthOriginal0_exact : widthOriginal0 67108864=original0 := rfl

def runOriginalShape0 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) :
    {t : State Word // run (model rest) (shapeOriginal0 rows pageWidth blockWidth laneWidth).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [shapeOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} :=
  runOriginalShape0 rest rows 33554432 8192 2048 s

theorem safeOriginalShape0 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) (b : RegionName→Nat)
    (readable : ∀ off < rows, address0 pageWidth blockWidth laneWidth off < b "input0") (out : rows≤b "vto_copy") :
    Safety.traceSafeList (model rest) b (shapeOriginal0 rows pageWidth blockWidth laneWidth).surfaceBody s := by
  simp [shapeOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro index
    first
    | exact index.isLt.trans_le out
    | exact readable index.val index.isLt

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 67108864 ≤ b "input0") (_fit : rows ≤ 67108864) (out : rows ≤ b "vto_copy") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s :=
  safeOriginalShape0 rest rows 33554432 8192 2048 s b
    (fun offset _ => (address0_bound offset).trans_le lower0) out

theorem frameOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy" ∨ rows ≤ i) :
    (runOriginal0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal0,runOriginalShape0]
  exact DenseRoundtrip.dense_frame rows "vto_copy" _ _ r i outside

#axiomsClean safeOriginal0
#axiomsClean frameOriginal0

def shapeCandidate0 (rows pageWidth blockWidth laneWidth : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r0_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (((((((r0_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r0_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r0_z % $(blockWidth))) / $(laneWidth)) % $(4)) * $(laneWidth)) + (((((r0_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r0_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r0_z % $(blockWidth))) % $(laneWidth))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

abbrev widthCandidate0 (rows : Nat) : ComputeKernel :=
  shapeCandidate0 rows 33554432 8192 2048

theorem widthCandidate0_exact : widthCandidate0 67108864=candidate0 := rfl

def runCandidateShape0 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) :
    {t : State Word // run (model rest) (shapeCandidate0 rows pageWidth blockWidth laneWidth).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [shapeCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

def runCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate0 rows).surfaceBody s=some t} :=
  runCandidateShape0 rest rows 33554432 8192 2048 s

theorem safeCandidateShape0 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) (b : RegionName→Nat)
    (readable : ∀ off < rows, address0 pageWidth blockWidth laneWidth off < b "input0") (out : rows≤b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (shapeCandidate0 rows pageWidth blockWidth laneWidth).surfaceBody s := by
  simp [shapeCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    intro index
    first
    | exact index.isLt.trans_le out
    | exact readable index.val index.isLt

theorem safeCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 67108864 ≤ b "input0") (_fit : rows ≤ 67108864) (out : rows ≤ b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (widthCandidate0 rows).surfaceBody s :=
  safeCandidateShape0 rest rows 33554432 8192 2048 s b
    (fun offset _ => (address0_bound offset).trans_le lower0) out

theorem frameCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy" ∨ rows ≤ i) :
    (runCandidate0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate0,runCandidateShape0]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy" _ _ r i outside

#axiomsClean safeCandidate0
#axiomsClean frameCandidate0

theorem values0 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤67108864)
    (same0 : ∀ off, off<67108864 → s.mem "input0" off=t.mem "input0" off)
    (j : Fin rows) :
    (runOriginal0 rest rows s).val.mem "vto_copy" j.val =
      (runCandidate0 rest rows t).val.mem "candidate_vto_copy" j.val := by
  have inside := j.isLt
  simp only [runOriginal0,runCandidate0,runOriginalShape0,runCandidateShape0]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values0

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written0 : RegionPair := ⟨"vto_copy","candidate_vto_copy",67108864⟩

attribute [local irreducible] runOriginal0 runCandidate0 in
theorem pairedAt0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 67108864) (cap_input0 : 67108864 ≤ limits "input0") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 67108864 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal0 rows).surfaceBody (widthCandidate0 rows).surfaceBody
      ⟨"vto_copy","candidate_vto_copy",rows⟩ s t a b := by
  have leftSafe := safeOriginal0 rest rows s limits cap_input0 fit (fit.trans cap_vto_copy)
  have rightSafe := safeCandidate0 rest rows t limits cap_input0 fit (fit.trans cap_candidate_vto_copy)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal0 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate0 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy" i=b.mem "candidate_vto_copy" i
    rw [ha,hb]
    exact values0 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal0 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate0 rest rows t r i outside

theorem pairedStage0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 67108864 ≤ limits "input0") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 67108864 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits original0.surfaceBody candidate0.surfaceBody written0 s t a b := by
  simpa only [widthOriginal0_exact,widthCandidate0_exact,written0] using
    pairedAt0 rest limits s t 67108864 (Nat.le_refl _) cap_input0 cap_vto_copy cap_candidate_vto_copy same0

#axiomsClean pairedAt0

#axiomsClean pairedStage0
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd

import bench.pretrain_kernels.tasks.local_fused_hc_head_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def address1 (pageWidth blockWidth laneWidth offset : Nat) : Nat :=
  let base := offset / pageWidth % 2 * pageWidth + offset / blockWidth % 4096 * blockWidth
  let laneOffset := base + offset % blockWidth
  base + laneOffset / laneWidth % 4 * laneWidth + laneOffset % laneWidth

theorem address1_bound (offset : Nat) :
    address1 33554432 8192 2048 offset < 67108864 := by
  unfold address1
  dsimp only
  omega

def shapeOriginal1 (rows pageWidth blockWidth laneWidth : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = tl.load($(input0_ptr) + ((((r1_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r1_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (((((((r1_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r1_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r1_z % $(blockWidth))) / $(laneWidth)) % $(4)) * $(laneWidth)) + (((((r1_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r1_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r1_z % $(blockWidth))) % $(laneWidth))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r1_z, r1_value)
  }

abbrev widthOriginal1 (rows : Nat) : ComputeKernel :=
  shapeOriginal1 rows 33554432 8192 2048

theorem widthOriginal1_exact : widthOriginal1 67108864=original1 := rfl

def runOriginalShape1 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) :
    {t : State Word // run (model rest) (shapeOriginal1 rows pageWidth blockWidth laneWidth).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [shapeOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

def runOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal1 rows).surfaceBody s=some t} :=
  runOriginalShape1 rest rows 33554432 8192 2048 s

theorem safeOriginalShape1 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) (b : RegionName→Nat)
    (readable : ∀ off < rows, address1 pageWidth blockWidth laneWidth off < b "input0") (out : rows≤b "vto_copy") :
    Safety.traceSafeList (model rest) b (shapeOriginal1 rows pageWidth blockWidth laneWidth).surfaceBody s := by
  simp [shapeOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 67108864 ≤ b "input0") (_fit : rows ≤ 67108864) (out : rows ≤ b "vto_copy") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s :=
  safeOriginalShape1 rest rows 33554432 8192 2048 s b
    (fun offset _ => (address1_bound offset).trans_le lower0) out

theorem frameOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy" ∨ rows ≤ i) :
    (runOriginal1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal1,runOriginalShape1]
  exact DenseRoundtrip.dense_frame rows "vto_copy" _ _ r i outside

#axiomsClean safeOriginal1
#axiomsClean frameOriginal1

def shapeCandidate1 (rows pageWidth blockWidth laneWidth : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = tl.load($(input0_ptr) + ((((r1_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r1_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (((((((r1_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r1_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r1_z % $(blockWidth))) / $(laneWidth)) % $(4)) * $(laneWidth)) + (((((r1_z / $(pageWidth)) % $(2)) * $(pageWidth)) + (((r1_z / $(blockWidth)) % $(4096)) * $(blockWidth)) + (r1_z % $(blockWidth))) % $(laneWidth))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r1_z, r1_value)
  }

abbrev widthCandidate1 (rows : Nat) : ComputeKernel :=
  shapeCandidate1 rows 33554432 8192 2048

theorem widthCandidate1_exact : widthCandidate1 67108864=candidate1 := rfl

def runCandidateShape1 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) :
    {t : State Word // run (model rest) (shapeCandidate1 rows pageWidth blockWidth laneWidth).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [shapeCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

def runCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate1 rows).surfaceBody s=some t} :=
  runCandidateShape1 rest rows 33554432 8192 2048 s

theorem safeCandidateShape1 (rest : Algebra Word) (rows pageWidth blockWidth laneWidth : Nat) (s : State Word) (b : RegionName→Nat)
    (readable : ∀ off < rows, address1 pageWidth blockWidth laneWidth off < b "input0") (out : rows≤b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (shapeCandidate1 rows pageWidth blockWidth laneWidth).surfaceBody s := by
  simp [shapeCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem safeCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 67108864 ≤ b "input0") (_fit : rows ≤ 67108864) (out : rows ≤ b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (widthCandidate1 rows).surfaceBody s :=
  safeCandidateShape1 rest rows 33554432 8192 2048 s b
    (fun offset _ => (address1_bound offset).trans_le lower0) out

theorem frameCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy" ∨ rows ≤ i) :
    (runCandidate1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate1,runCandidateShape1]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy" _ _ r i outside

#axiomsClean safeCandidate1
#axiomsClean frameCandidate1

theorem values1 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤67108864)
    (same0 : ∀ off, off<67108864 → s.mem "input0" off=t.mem "input0" off)
    (j : Fin rows) :
    (runOriginal1 rest rows s).val.mem "vto_copy" j.val =
      (runCandidate1 rest rows t).val.mem "candidate_vto_copy" j.val := by
  have inside := j.isLt
  simp only [runOriginal1,runCandidate1,runOriginalShape1,runCandidateShape1]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values1

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written1 : RegionPair := ⟨"vto_copy","candidate_vto_copy",67108864⟩

attribute [local irreducible] runOriginal1 runCandidate1 in
theorem pairedAt1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 67108864) (cap_input0 : 67108864 ≤ limits "input0") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 67108864 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal1 rows).surfaceBody (widthCandidate1 rows).surfaceBody
      ⟨"vto_copy","candidate_vto_copy",rows⟩ s t a b := by
  have leftSafe := safeOriginal1 rest rows s limits cap_input0 fit (fit.trans cap_vto_copy)
  have rightSafe := safeCandidate1 rest rows t limits cap_input0 fit (fit.trans cap_candidate_vto_copy)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal1 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate1 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy" i=b.mem "candidate_vto_copy" i
    rw [ha,hb]
    exact values1 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal1 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate1 rest rows t r i outside

theorem pairedStage1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 67108864 ≤ limits "input0") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 67108864 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits original1.surfaceBody candidate1.surfaceBody written1 s t a b := by
  simpa only [widthOriginal1_exact,widthCandidate1_exact,written1] using
    pairedAt1 rest limits s t 67108864 (Nat.le_refl _) cap_input0 cap_vto_copy cap_candidate_vto_copy same0

#axiomsClean pairedAt1

#axiomsClean pairedStage1
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

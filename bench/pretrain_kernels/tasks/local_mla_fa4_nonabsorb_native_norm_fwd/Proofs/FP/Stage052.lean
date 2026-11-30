import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal52 (rows : Nat) : ComputeKernel :=
  let vcat_1_ptr : RegionName := "vcat_1"
  let vbmm_ptr : RegionName := "vbmm"
  let vcat_3_ptr : RegionName := "vcat_3"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = tl.where((r52_z % $(192)) < $(128), tl.load($(vbmm_ptr) + ((((((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) / $(1024)) % $(256)) * $(1024)) + (((((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(vcat_1_ptr) + ((((((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) / $(8192)) % $(2)) * $(8192)) + (((((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) / $(64)) % $(128)) * $(64)) + (((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(vcat_3_ptr) + r52_z, r52_value)
  }

theorem widthOriginal52_exact : widthOriginal52 393216=original52 := rfl

def runOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal52 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 262144≤b "vbmm") (lower1 : 16384≤b "vcat_1") (fit : rows≤393216) (out : rows≤b "vcat_3") :
    Safety.traceSafeList (model rest) b (widthOriginal52 rows).surfaceBody s := by
  simp [widthOriginal52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_3" ∨ rows ≤ i) :
    (runOriginal52 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal52]
  exact DenseRoundtrip.dense_frame rows "vcat_3" _ _ r i outside

#axiomsClean safeOriginal52
#axiomsClean frameOriginal52

def widthCandidate52 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = tl.where((r52_z % $(192)) < $(128), tl.load($(candidate_vbmm_ptr) + ((((((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) / $(1024)) % $(256)) * $(1024)) + (((((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vcat_1_ptr) + ((((((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) / $(8192)) % $(2)) * $(8192)) + (((((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) / $(64)) % $(128)) * $(64)) + (((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(candidate_vcat_3_ptr) + r52_z, r52_value)
  }

theorem widthCandidate52_exact : widthCandidate52 393216=candidate52 := rfl

def runCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate52 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 262144≤b "candidate_vbmm") (lower1 : 16384≤b "candidate_vcat_1") (fit : rows≤393216) (out : rows≤b "candidate_vcat_3") :
    Safety.traceSafeList (model rest) b (widthCandidate52 rows).surfaceBody s := by
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_3" ∨ rows ≤ i) :
    (runCandidate52 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate52]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_3" _ _ r i outside

#axiomsClean safeCandidate52
#axiomsClean frameCandidate52

theorem values52 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<262144 → s.mem "vbmm" off=t.mem "candidate_vbmm" off) (same1 : ∀ off, off<16384 → s.mem "vcat_1" off=t.mem "candidate_vcat_1" off)
    (j : Fin rows) :
    (runOriginal52 rest rows s).val.mem "vcat_3" j.val =
      (runCandidate52 rest rows t).val.mem "candidate_vcat_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal52,runCandidate52]
  rw [PointwiseScratch.dense_at rows "vcat_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values52

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written52 : RegionPair := ⟨"vcat_3","candidate_vcat_3",393216⟩

attribute [local irreducible] runOriginal52 runCandidate52 in
theorem pairedAt52 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vbmm : 262144 ≤ limits "vbmm") (cap_vcat_1 : 16384 ≤ limits "vcat_1") (cap_candidate_vbmm : 262144 ≤ limits "candidate_vbmm") (cap_candidate_vcat_1 : 16384 ≤ limits "candidate_vcat_1") (cap_vcat_3 : 393216 ≤ limits "vcat_3") (cap_candidate_vcat_3 : 393216 ≤ limits "candidate_vcat_3") (same0 : ∀ off, off < 262144 → s.mem "vbmm" off = t.mem "candidate_vbmm" off) (same1 : ∀ off, off < 16384 → s.mem "vcat_1" off = t.mem "candidate_vcat_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal52 rows).surfaceBody (widthCandidate52 rows).surfaceBody
      ⟨"vcat_3","candidate_vcat_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal52 rest rows s limits cap_vbmm cap_vcat_1 fit (fit.trans cap_vcat_3)
  have rightSafe := safeCandidate52 rest rows t limits cap_candidate_vbmm cap_candidate_vcat_1 fit (fit.trans cap_candidate_vcat_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal52 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate52 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat_3" i=b.mem "candidate_vcat_3" i
    rw [ha,hb]
    exact values52 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal52 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate52 rest rows t r i outside

theorem pairedStage52 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm : 262144 ≤ limits "vbmm") (cap_vcat_1 : 16384 ≤ limits "vcat_1") (cap_candidate_vbmm : 262144 ≤ limits "candidate_vbmm") (cap_candidate_vcat_1 : 16384 ≤ limits "candidate_vcat_1") (cap_vcat_3 : 393216 ≤ limits "vcat_3") (cap_candidate_vcat_3 : 393216 ≤ limits "candidate_vcat_3") (same0 : ∀ off, off < 262144 → s.mem "vbmm" off = t.mem "candidate_vbmm" off) (same1 : ∀ off, off < 16384 → s.mem "vcat_1" off = t.mem "candidate_vcat_1" off) :
    ∃ a b, StageResult (model rest) limits original52.surfaceBody candidate52.surfaceBody written52 s t a b := by
  simpa only [widthOriginal52_exact,widthCandidate52_exact,written52] using
    pairedAt52 rest limits s t 393216 (Nat.le_refl _) cap_vbmm cap_vcat_1 cap_candidate_vbmm cap_candidate_vcat_1 cap_vcat_3 cap_candidate_vcat_3 same0 same1

#axiomsClean pairedAt52

#axiomsClean pairedStage52
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

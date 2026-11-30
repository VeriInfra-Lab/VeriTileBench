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

def widthOriginal60 (rows : Nat) : ComputeKernel :=
  let vmul_19_ptr : RegionName := "vmul_19"
  let vgt_ptr : RegionName := "vgt"
  let vmasked_fill_2_ptr : RegionName := "vmasked_fill_2"
  triton {
    r60_z = tl.arange($(rows))
    r60_value = tl.where(tl.load($(vgt_ptr) + ((((r60_z / $(128)) % $(128)) * $(128)) + (r60_z % $(128))), dtype=tl.int1), -inf, tl.load($(vmul_19_ptr) + ((((r60_z / $(16384)) % $(8)) * $(16384)) + (((r60_z / $(128)) % $(128)) * $(128)) + (r60_z % $(128))), dtype=tl.float32))
    r60_value = r60_value.to(tl.float32)
    r60_value = tl.broadcast_to(r60_value, [$(rows)])
    tl.store($(vmasked_fill_2_ptr) + r60_z, r60_value)
  }

theorem widthOriginal60_exact : widthOriginal60 131072=original60 := rfl

def runOriginal60 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal60 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal60 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vgt") (lower1 : 131072≤b "vmul_19") (fit : rows≤131072) (out : rows≤b "vmasked_fill_2") :
    Safety.traceSafeList (model rest) b (widthOriginal60 rows).surfaceBody s := by
  simp [widthOriginal60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal60 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmasked_fill_2" ∨ rows ≤ i) :
    (runOriginal60 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal60]
  exact DenseRoundtrip.dense_frame rows "vmasked_fill_2" _ _ r i outside

#axiomsClean safeOriginal60
#axiomsClean frameOriginal60

def widthCandidate60 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_19_ptr : RegionName := "candidate_vmul_19"
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  triton {
    r60_z = tl.arange($(rows))
    r60_value = tl.where(tl.load($(candidate_vgt_ptr) + ((((r60_z / $(128)) % $(128)) * $(128)) + (r60_z % $(128))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_19_ptr) + ((((r60_z / $(16384)) % $(8)) * $(16384)) + (((r60_z / $(128)) % $(128)) * $(128)) + (r60_z % $(128))), dtype=tl.float32))
    r60_value = r60_value.to(tl.float32)
    r60_value = tl.broadcast_to(r60_value, [$(rows)])
    tl.store($(candidate_vmasked_fill_2_ptr) + r60_z, r60_value)
  }

theorem widthCandidate60_exact : widthCandidate60 131072=candidate60 := rfl

def runCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate60 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vgt") (lower1 : 131072≤b "candidate_vmul_19") (fit : rows≤131072) (out : rows≤b "candidate_vmasked_fill_2") :
    Safety.traceSafeList (model rest) b (widthCandidate60 rows).surfaceBody s := by
  simp [widthCandidate60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmasked_fill_2" ∨ rows ≤ i) :
    (runCandidate60 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate60]
  exact DenseRoundtrip.dense_frame rows "candidate_vmasked_fill_2" _ _ r i outside

#axiomsClean safeCandidate60
#axiomsClean frameCandidate60

theorem values60 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<16384 → s.mem "vgt" off=t.mem "candidate_vgt" off) (same1 : ∀ off, off<131072 → s.mem "vmul_19" off=t.mem "candidate_vmul_19" off)
    (j : Fin rows) :
    (runOriginal60 rest rows s).val.mem "vmasked_fill_2" j.val =
      (runCandidate60 rest rows t).val.mem "candidate_vmasked_fill_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal60,runCandidate60]
  rw [PointwiseScratch.dense_at rows "vmasked_fill_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmasked_fill_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values60

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written60 : RegionPair := ⟨"vmasked_fill_2","candidate_vmasked_fill_2",131072⟩

attribute [local irreducible] runOriginal60 runCandidate60 in
theorem pairedAt60 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vgt : 16384 ≤ limits "vgt") (cap_vmul_19 : 131072 ≤ limits "vmul_19") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vmul_19 : 131072 ≤ limits "candidate_vmul_19") (cap_vmasked_fill_2 : 131072 ≤ limits "vmasked_fill_2") (cap_candidate_vmasked_fill_2 : 131072 ≤ limits "candidate_vmasked_fill_2") (same0 : ∀ off, off < 16384 → s.mem "vgt" off = t.mem "candidate_vgt" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_19" off = t.mem "candidate_vmul_19" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal60 rows).surfaceBody (widthCandidate60 rows).surfaceBody
      ⟨"vmasked_fill_2","candidate_vmasked_fill_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal60 rest rows s limits cap_vgt cap_vmul_19 fit (fit.trans cap_vmasked_fill_2)
  have rightSafe := safeCandidate60 rest rows t limits cap_candidate_vgt cap_candidate_vmul_19 fit (fit.trans cap_candidate_vmasked_fill_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal60 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate60 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmasked_fill_2" i=b.mem "candidate_vmasked_fill_2" i
    rw [ha,hb]
    exact values60 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal60 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate60 rest rows t r i outside

theorem pairedStage60 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt : 16384 ≤ limits "vgt") (cap_vmul_19 : 131072 ≤ limits "vmul_19") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vmul_19 : 131072 ≤ limits "candidate_vmul_19") (cap_vmasked_fill_2 : 131072 ≤ limits "vmasked_fill_2") (cap_candidate_vmasked_fill_2 : 131072 ≤ limits "candidate_vmasked_fill_2") (same0 : ∀ off, off < 16384 → s.mem "vgt" off = t.mem "candidate_vgt" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_19" off = t.mem "candidate_vmul_19" off) :
    ∃ a b, StageResult (model rest) limits original60.surfaceBody candidate60.surfaceBody written60 s t a b := by
  simpa only [widthOriginal60_exact,widthCandidate60_exact,written60] using
    pairedAt60 rest limits s t 131072 (Nat.le_refl _) cap_vgt cap_vmul_19 cap_candidate_vgt cap_candidate_vmul_19 cap_vmasked_fill_2 cap_candidate_vmasked_fill_2 same0 same1

#axiomsClean pairedAt60

#axiomsClean pairedStage60
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

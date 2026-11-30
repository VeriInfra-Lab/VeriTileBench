import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal92 (rows : Nat) : ComputeKernel :=
  let vmasked_fill_5_ptr : RegionName := "vmasked_fill_5"
  let vmul_22_ptr : RegionName := "vmul_22"
  triton {
    r92_z = tl.arange($(rows))
    r92_value = (tl.load($(vmasked_fill_5_ptr) + ((((r92_z / $(16384)) % $(8)) * $(16384)) + (((r92_z / $(128)) % $(128)) * $(128)) + (r92_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r92_value = r92_value.to(tl.float32)
    r92_value = tl.broadcast_to(r92_value, [$(rows)])
    tl.store($(vmul_22_ptr) + r92_z, r92_value)
  }

theorem widthOriginal92_exact : widthOriginal92 131072=original92 := rfl

def runOriginal92 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal92 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal92 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmasked_fill_5") (fit : rows≤131072) (out : rows≤b "vmul_22") :
    Safety.traceSafeList (model rest) b (widthOriginal92 rows).surfaceBody s := by
  simp [widthOriginal92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal92 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_22" ∨ rows ≤ i) :
    (runOriginal92 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal92]
  exact DenseRoundtrip.dense_frame rows "vmul_22" _ _ r i outside

#axiomsClean safeOriginal92
#axiomsClean frameOriginal92

def widthCandidate92 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_5_ptr : RegionName := "candidate_vmasked_fill_5"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  triton {
    r92_z = tl.arange($(rows))
    r92_value = (tl.load($(candidate_vmasked_fill_5_ptr) + ((((r92_z / $(16384)) % $(8)) * $(16384)) + (((r92_z / $(128)) % $(128)) * $(128)) + (r92_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r92_value = r92_value.to(tl.float32)
    r92_value = tl.broadcast_to(r92_value, [$(rows)])
    tl.store($(candidate_vmul_22_ptr) + r92_z, r92_value)
  }

theorem widthCandidate92_exact : widthCandidate92 131072=candidate92 := rfl

def runCandidate92 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate92 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate92 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmasked_fill_5") (fit : rows≤131072) (out : rows≤b "candidate_vmul_22") :
    Safety.traceSafeList (model rest) b (widthCandidate92 rows).surfaceBody s := by
  simp [widthCandidate92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate92 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_22" ∨ rows ≤ i) :
    (runCandidate92 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate92]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_22" _ _ r i outside

#axiomsClean safeCandidate92
#axiomsClean frameCandidate92

theorem values92 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmasked_fill_5" off=t.mem "candidate_vmasked_fill_5" off)
    (j : Fin rows) :
    (runOriginal92 rest rows s).val.mem "vmul_22" j.val =
      (runCandidate92 rest rows t).val.mem "candidate_vmul_22" j.val := by
  have inside := j.isLt
  simp only [runOriginal92,runCandidate92]
  rw [PointwiseScratch.dense_at rows "vmul_22" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_22" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values92

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written92 : RegionPair := ⟨"vmul_22","candidate_vmul_22",131072⟩

attribute [local irreducible] runOriginal92 runCandidate92 in
theorem pairedAt92 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmasked_fill_5 : 131072 ≤ limits "vmasked_fill_5") (cap_candidate_vmasked_fill_5 : 131072 ≤ limits "candidate_vmasked_fill_5") (cap_vmul_22 : 131072 ≤ limits "vmul_22") (cap_candidate_vmul_22 : 131072 ≤ limits "candidate_vmul_22") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_5" off = t.mem "candidate_vmasked_fill_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal92 rows).surfaceBody (widthCandidate92 rows).surfaceBody
      ⟨"vmul_22","candidate_vmul_22",rows⟩ s t a b := by
  have leftSafe := safeOriginal92 rest rows s limits cap_vmasked_fill_5 fit (fit.trans cap_vmul_22)
  have rightSafe := safeCandidate92 rest rows t limits cap_candidate_vmasked_fill_5 fit (fit.trans cap_candidate_vmul_22)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal92 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate92 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_22" i=b.mem "candidate_vmul_22" i
    rw [ha,hb]
    exact values92 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal92 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate92 rest rows t r i outside

theorem pairedStage92 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_5 : 131072 ≤ limits "vmasked_fill_5") (cap_candidate_vmasked_fill_5 : 131072 ≤ limits "candidate_vmasked_fill_5") (cap_vmul_22 : 131072 ≤ limits "vmul_22") (cap_candidate_vmul_22 : 131072 ≤ limits "candidate_vmul_22") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_5" off = t.mem "candidate_vmasked_fill_5" off) :
    ∃ a b, StageResult (model rest) limits original92.surfaceBody candidate92.surfaceBody written92 s t a b := by
  simpa only [widthOriginal92_exact,widthCandidate92_exact,written92] using
    pairedAt92 rest limits s t 131072 (Nat.le_refl _) cap_vmasked_fill_5 cap_candidate_vmasked_fill_5 cap_vmul_22 cap_candidate_vmul_22 same0

#axiomsClean pairedAt92

#axiomsClean pairedStage92
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

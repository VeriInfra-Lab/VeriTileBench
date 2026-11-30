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

def widthOriginal79 (rows : Nat) : ComputeKernel :=
  let vmasked_fill_4_ptr : RegionName := "vmasked_fill_4"
  let vmul_21_ptr : RegionName := "vmul_21"
  triton {
    r79_z = tl.arange($(rows))
    r79_value = (tl.load($(vmasked_fill_4_ptr) + ((((r79_z / $(16384)) % $(8)) * $(16384)) + (((r79_z / $(128)) % $(128)) * $(128)) + (r79_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r79_value = r79_value.to(tl.float32)
    r79_value = tl.broadcast_to(r79_value, [$(rows)])
    tl.store($(vmul_21_ptr) + r79_z, r79_value)
  }

theorem widthOriginal79_exact : widthOriginal79 131072=original79 := rfl

def runOriginal79 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal79 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal79,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal79 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmasked_fill_4") (fit : rows≤131072) (out : rows≤b "vmul_21") :
    Safety.traceSafeList (model rest) b (widthOriginal79 rows).surfaceBody s := by
  simp [widthOriginal79,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal79 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_21" ∨ rows ≤ i) :
    (runOriginal79 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal79]
  exact DenseRoundtrip.dense_frame rows "vmul_21" _ _ r i outside

#axiomsClean safeOriginal79
#axiomsClean frameOriginal79

def widthCandidate79 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_4_ptr : RegionName := "candidate_vmasked_fill_4"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  triton {
    r79_z = tl.arange($(rows))
    r79_value = (tl.load($(candidate_vmasked_fill_4_ptr) + ((((r79_z / $(16384)) % $(8)) * $(16384)) + (((r79_z / $(128)) % $(128)) * $(128)) + (r79_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r79_value = r79_value.to(tl.float32)
    r79_value = tl.broadcast_to(r79_value, [$(rows)])
    tl.store($(candidate_vmul_21_ptr) + r79_z, r79_value)
  }

theorem widthCandidate79_exact : widthCandidate79 131072=candidate79 := rfl

def runCandidate79 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate79 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate79,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate79 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmasked_fill_4") (fit : rows≤131072) (out : rows≤b "candidate_vmul_21") :
    Safety.traceSafeList (model rest) b (widthCandidate79 rows).surfaceBody s := by
  simp [widthCandidate79,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate79 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_21" ∨ rows ≤ i) :
    (runCandidate79 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate79]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_21" _ _ r i outside

#axiomsClean safeCandidate79
#axiomsClean frameCandidate79

theorem values79 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmasked_fill_4" off=t.mem "candidate_vmasked_fill_4" off)
    (j : Fin rows) :
    (runOriginal79 rest rows s).val.mem "vmul_21" j.val =
      (runCandidate79 rest rows t).val.mem "candidate_vmul_21" j.val := by
  have inside := j.isLt
  simp only [runOriginal79,runCandidate79]
  rw [PointwiseScratch.dense_at rows "vmul_21" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_21" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values79

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written79 : RegionPair := ⟨"vmul_21","candidate_vmul_21",131072⟩

attribute [local irreducible] runOriginal79 runCandidate79 in
theorem pairedAt79 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmasked_fill_4 : 131072 ≤ limits "vmasked_fill_4") (cap_candidate_vmasked_fill_4 : 131072 ≤ limits "candidate_vmasked_fill_4") (cap_vmul_21 : 131072 ≤ limits "vmul_21") (cap_candidate_vmul_21 : 131072 ≤ limits "candidate_vmul_21") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_4" off = t.mem "candidate_vmasked_fill_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal79 rows).surfaceBody (widthCandidate79 rows).surfaceBody
      ⟨"vmul_21","candidate_vmul_21",rows⟩ s t a b := by
  have leftSafe := safeOriginal79 rest rows s limits cap_vmasked_fill_4 fit (fit.trans cap_vmul_21)
  have rightSafe := safeCandidate79 rest rows t limits cap_candidate_vmasked_fill_4 fit (fit.trans cap_candidate_vmul_21)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal79 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate79 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_21" i=b.mem "candidate_vmul_21" i
    rw [ha,hb]
    exact values79 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal79 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate79 rest rows t r i outside

theorem pairedStage79 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_4 : 131072 ≤ limits "vmasked_fill_4") (cap_candidate_vmasked_fill_4 : 131072 ≤ limits "candidate_vmasked_fill_4") (cap_vmul_21 : 131072 ≤ limits "vmul_21") (cap_candidate_vmul_21 : 131072 ≤ limits "candidate_vmul_21") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_4" off = t.mem "candidate_vmasked_fill_4" off) :
    ∃ a b, StageResult (model rest) limits original79.surfaceBody candidate79.surfaceBody written79 s t a b := by
  simpa only [widthOriginal79_exact,widthCandidate79_exact,written79] using
    pairedAt79 rest limits s t 131072 (Nat.le_refl _) cap_vmasked_fill_4 cap_candidate_vmasked_fill_4 cap_vmul_21 cap_candidate_vmul_21 same0

#axiomsClean pairedAt79

#axiomsClean pairedStage79
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

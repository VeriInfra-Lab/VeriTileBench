import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal37 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vmul_14_ptr : RegionName := "vmul_14"
  let vmul_15_ptr : RegionName := "vmul_15"
  triton {
    r37_z = tl.arange($(rows))
    r37_value = (tl.load($(vdiv_ptr) + ((((r37_z / $(67108864)) % $(2)) * $(67108864)) + (((r37_z / $(16384)) % $(4096)) * $(16384)) + (r37_z % $(16384))), dtype=tl.float32) * tl.load($(vmul_14_ptr) + ((((r37_z / $(67108864)) % $(2)) * $(67108864)) + (((r37_z / $(16384)) % $(4096)) * $(16384)) + (r37_z % $(16384))), dtype=tl.float32))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(rows)])
    tl.store($(vmul_15_ptr) + r37_z, r37_value)
  }

theorem widthOriginal37_exact : widthOriginal37 134217728=original37 := rfl

def runOriginal37 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal37 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal37 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vdiv") (lower1 : 134217728≤b "vmul_14") (fit : rows≤134217728) (out : rows≤b "vmul_15") :
    Safety.traceSafeList (model rest) b (widthOriginal37 rows).surfaceBody s := by
  simp [widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal37 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_15" ∨ rows ≤ i) :
    (runOriginal37 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal37]
  exact DenseRoundtrip.dense_frame rows "vmul_15" _ _ r i outside

#axiomsClean safeOriginal37
#axiomsClean frameOriginal37

def widthCandidate37 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  triton {
    r37_z = tl.arange($(rows))
    r37_value = (tl.load($(candidate_vdiv_ptr) + ((((r37_z / $(67108864)) % $(2)) * $(67108864)) + (((r37_z / $(16384)) % $(4096)) * $(16384)) + (r37_z % $(16384))), dtype=tl.float32) * tl.load($(candidate_vmul_14_ptr) + ((((r37_z / $(67108864)) % $(2)) * $(67108864)) + (((r37_z / $(16384)) % $(4096)) * $(16384)) + (r37_z % $(16384))), dtype=tl.float32))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(rows)])
    tl.store($(candidate_vmul_15_ptr) + r37_z, r37_value)
  }

theorem widthCandidate37_exact : widthCandidate37 134217728=candidate37 := rfl

def runCandidate37 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate37 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate37 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vdiv") (lower1 : 134217728≤b "candidate_vmul_14") (fit : rows≤134217728) (out : rows≤b "candidate_vmul_15") :
    Safety.traceSafeList (model rest) b (widthCandidate37 rows).surfaceBody s := by
  simp [widthCandidate37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate37 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_15" ∨ rows ≤ i) :
    (runCandidate37 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate37]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_15" _ _ r i outside

#axiomsClean safeCandidate37
#axiomsClean frameCandidate37

theorem values37 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) (same1 : ∀ off, off<134217728 → s.mem "vmul_14" off=t.mem "candidate_vmul_14" off)
    (j : Fin rows) :
    (runOriginal37 rest rows s).val.mem "vmul_15" j.val =
      (runCandidate37 rest rows t).val.mem "candidate_vmul_15" j.val := by
  have inside := j.isLt
  simp only [runOriginal37,runCandidate37]
  rw [PointwiseScratch.dense_at rows "vmul_15" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_15" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values37

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written37 : RegionPair := ⟨"vmul_15","candidate_vmul_15",134217728⟩

attribute [local irreducible] runOriginal37 runCandidate37 in
theorem pairedAt37 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vdiv : 134217728 ≤ limits "vdiv") (cap_vmul_14 : 134217728 ≤ limits "vmul_14") (cap_candidate_vdiv : 134217728 ≤ limits "candidate_vdiv") (cap_candidate_vmul_14 : 134217728 ≤ limits "candidate_vmul_14") (cap_vmul_15 : 134217728 ≤ limits "vmul_15") (cap_candidate_vmul_15 : 134217728 ≤ limits "candidate_vmul_15") (same0 : ∀ off, off < 134217728 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_14" off = t.mem "candidate_vmul_14" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal37 rows).surfaceBody (widthCandidate37 rows).surfaceBody
      ⟨"vmul_15","candidate_vmul_15",rows⟩ s t a b := by
  have leftSafe := safeOriginal37 rest rows s limits cap_vdiv cap_vmul_14 fit (fit.trans cap_vmul_15)
  have rightSafe := safeCandidate37 rest rows t limits cap_candidate_vdiv cap_candidate_vmul_14 fit (fit.trans cap_candidate_vmul_15)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal37 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate37 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_15" i=b.mem "candidate_vmul_15" i
    rw [ha,hb]
    exact values37 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal37 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate37 rest rows t r i outside

theorem pairedStage37 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv : 134217728 ≤ limits "vdiv") (cap_vmul_14 : 134217728 ≤ limits "vmul_14") (cap_candidate_vdiv : 134217728 ≤ limits "candidate_vdiv") (cap_candidate_vmul_14 : 134217728 ≤ limits "candidate_vmul_14") (cap_vmul_15 : 134217728 ≤ limits "vmul_15") (cap_candidate_vmul_15 : 134217728 ≤ limits "candidate_vmul_15") (same0 : ∀ off, off < 134217728 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_14" off = t.mem "candidate_vmul_14" off) :
    ∃ a b, StageResult (model rest) limits original37.surfaceBody candidate37.surfaceBody written37 s t a b := by
  simpa only [widthOriginal37_exact,widthCandidate37_exact,written37] using
    pairedAt37 rest limits s t 134217728 (Nat.le_refl _) cap_vdiv cap_vmul_14 cap_candidate_vdiv cap_candidate_vmul_14 cap_vmul_15 cap_candidate_vmul_15 same0 same1

#axiomsClean pairedAt37

#axiomsClean pairedStage37
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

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

def widthOriginal161 (rows : Nat) : ComputeKernel :=
  let vmm_5_ptr : RegionName := "vmm_5"
  let vmm_7_ptr : RegionName := "vmm_7"
  let vadd_20_ptr : RegionName := "vadd_20"
  triton {
    r161_z = tl.arange($(rows))
    r161_value = (tl.load($(vmm_5_ptr) + ((((r161_z / $(65536)) % $(2)) * $(65536)) + (((r161_z / $(512)) % $(128)) * $(512)) + (r161_z % $(512))), dtype=tl.bfloat16) + tl.load($(vmm_7_ptr) + ((((r161_z / $(65536)) % $(2)) * $(65536)) + (((r161_z / $(512)) % $(128)) * $(512)) + (r161_z % $(512))), dtype=tl.bfloat16))
    r161_value = r161_value.to(tl.bfloat16)
    r161_value = tl.broadcast_to(r161_value, [$(rows)])
    tl.store($(vadd_20_ptr) + r161_z, r161_value)
  }

theorem widthOriginal161_exact : widthOriginal161 131072=original161 := rfl

def runOriginal161 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal161 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal161,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal161 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmm_5") (lower1 : 131072≤b "vmm_7") (fit : rows≤131072) (out : rows≤b "vadd_20") :
    Safety.traceSafeList (model rest) b (widthOriginal161 rows).surfaceBody s := by
  simp [widthOriginal161,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal161 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_20" ∨ rows ≤ i) :
    (runOriginal161 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal161]
  exact DenseRoundtrip.dense_frame rows "vadd_20" _ _ r i outside

#axiomsClean safeOriginal161
#axiomsClean frameOriginal161

def widthCandidate161 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  triton {
    r161_z = tl.arange($(rows))
    r161_value = (tl.load($(candidate_vmm_5_ptr) + ((((r161_z / $(65536)) % $(2)) * $(65536)) + (((r161_z / $(512)) % $(128)) * $(512)) + (r161_z % $(512))), dtype=tl.bfloat16) + tl.load($(candidate_vmm_7_ptr) + ((((r161_z / $(65536)) % $(2)) * $(65536)) + (((r161_z / $(512)) % $(128)) * $(512)) + (r161_z % $(512))), dtype=tl.bfloat16))
    r161_value = r161_value.to(tl.bfloat16)
    r161_value = tl.broadcast_to(r161_value, [$(rows)])
    tl.store($(candidate_vadd_20_ptr) + r161_z, r161_value)
  }

theorem widthCandidate161_exact : widthCandidate161 131072=candidate161 := rfl

def runCandidate161 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate161 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate161,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate161 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmm_5") (lower1 : 131072≤b "candidate_vmm_7") (fit : rows≤131072) (out : rows≤b "candidate_vadd_20") :
    Safety.traceSafeList (model rest) b (widthCandidate161 rows).surfaceBody s := by
  simp [widthCandidate161,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate161 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_20" ∨ rows ≤ i) :
    (runCandidate161 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate161]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_20" _ _ r i outside

#axiomsClean safeCandidate161
#axiomsClean frameCandidate161

theorem values161 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmm_5" off=t.mem "candidate_vmm_5" off) (same1 : ∀ off, off<131072 → s.mem "vmm_7" off=t.mem "candidate_vmm_7" off)
    (j : Fin rows) :
    (runOriginal161 rest rows s).val.mem "vadd_20" j.val =
      (runCandidate161 rest rows t).val.mem "candidate_vadd_20" j.val := by
  have inside := j.isLt
  simp only [runOriginal161,runCandidate161]
  rw [PointwiseScratch.dense_at rows "vadd_20" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_20" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values161

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written161 : RegionPair := ⟨"vadd_20","candidate_vadd_20",131072⟩

attribute [local irreducible] runOriginal161 runCandidate161 in
theorem pairedAt161 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmm_5 : 131072 ≤ limits "vmm_5") (cap_vmm_7 : 131072 ≤ limits "vmm_7") (cap_candidate_vmm_5 : 131072 ≤ limits "candidate_vmm_5") (cap_candidate_vmm_7 : 131072 ≤ limits "candidate_vmm_7") (cap_vadd_20 : 131072 ≤ limits "vadd_20") (cap_candidate_vadd_20 : 131072 ≤ limits "candidate_vadd_20") (same0 : ∀ off, off < 131072 → s.mem "vmm_5" off = t.mem "candidate_vmm_5" off) (same1 : ∀ off, off < 131072 → s.mem "vmm_7" off = t.mem "candidate_vmm_7" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal161 rows).surfaceBody (widthCandidate161 rows).surfaceBody
      ⟨"vadd_20","candidate_vadd_20",rows⟩ s t a b := by
  have leftSafe := safeOriginal161 rest rows s limits cap_vmm_5 cap_vmm_7 fit (fit.trans cap_vadd_20)
  have rightSafe := safeCandidate161 rest rows t limits cap_candidate_vmm_5 cap_candidate_vmm_7 fit (fit.trans cap_candidate_vadd_20)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal161 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate161 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_20" i=b.mem "candidate_vadd_20" i
    rw [ha,hb]
    exact values161 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal161 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate161 rest rows t r i outside

theorem pairedStage161 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_5 : 131072 ≤ limits "vmm_5") (cap_vmm_7 : 131072 ≤ limits "vmm_7") (cap_candidate_vmm_5 : 131072 ≤ limits "candidate_vmm_5") (cap_candidate_vmm_7 : 131072 ≤ limits "candidate_vmm_7") (cap_vadd_20 : 131072 ≤ limits "vadd_20") (cap_candidate_vadd_20 : 131072 ≤ limits "candidate_vadd_20") (same0 : ∀ off, off < 131072 → s.mem "vmm_5" off = t.mem "candidate_vmm_5" off) (same1 : ∀ off, off < 131072 → s.mem "vmm_7" off = t.mem "candidate_vmm_7" off) :
    ∃ a b, StageResult (model rest) limits original161.surfaceBody candidate161.surfaceBody written161 s t a b := by
  simpa only [widthOriginal161_exact,widthCandidate161_exact,written161] using
    pairedAt161 rest limits s t 131072 (Nat.le_refl _) cap_vmm_5 cap_vmm_7 cap_candidate_vmm_5 cap_candidate_vmm_7 cap_vadd_20 cap_candidate_vadd_20 same0 same1

#axiomsClean pairedAt161

#axiomsClean pairedStage161
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

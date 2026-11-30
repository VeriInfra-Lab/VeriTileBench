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

def widthOriginal9 (rows : Nat) : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.load($(vmul_ptr) + ((((r9_z / $(512)) % $(256)) * $(512)) + (r9_z % $(512))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 131072=original9 := rfl

def runOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmul") (fit : rows≤131072) (out : rows≤b "vto_copy") :
    Safety.traceSafeList (model rest) b (widthOriginal9 rows).surfaceBody s := by
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vto_copy" _ _ r i outside

#axiomsClean safeOriginal9
#axiomsClean frameOriginal9

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.load($(candidate_vmul_ptr) + ((((r9_z / $(512)) % $(256)) * $(512)) + (r9_z % $(512))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 131072=candidate9 := rfl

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
    (lower0 : 131072≤b "candidate_vmul") (fit : rows≤131072) (out : rows≤b "candidate_vto_copy") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy" _ _ r i outside

#axiomsClean safeCandidate9
#axiomsClean frameCandidate9

theorem values9 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmul" off=t.mem "candidate_vmul" off)
    (j : Fin rows) :
    (runOriginal9 rest rows s).val.mem "vto_copy" j.val =
      (runCandidate9 rest rows t).val.mem "candidate_vto_copy" j.val := by
  have inside := j.isLt
  simp only [runOriginal9,runCandidate9]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values9

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written9 : RegionPair := ⟨"vto_copy","candidate_vto_copy",131072⟩

attribute [local irreducible] runOriginal9 runCandidate9 in
theorem pairedAt9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (cap_vto_copy : 131072 ≤ limits "vto_copy") (cap_candidate_vto_copy : 131072 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 131072 → s.mem "vmul" off = t.mem "candidate_vmul" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal9 rows).surfaceBody (widthCandidate9 rows).surfaceBody
      ⟨"vto_copy","candidate_vto_copy",rows⟩ s t a b := by
  have leftSafe := safeOriginal9 rest rows s limits cap_vmul fit (fit.trans cap_vto_copy)
  have rightSafe := safeCandidate9 rest rows t limits cap_candidate_vmul fit (fit.trans cap_candidate_vto_copy)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal9 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate9 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy" i=b.mem "candidate_vto_copy" i
    rw [ha,hb]
    exact values9 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal9 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate9 rest rows t r i outside

theorem pairedStage9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (cap_vto_copy : 131072 ≤ limits "vto_copy") (cap_candidate_vto_copy : 131072 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 131072 → s.mem "vmul" off = t.mem "candidate_vmul" off) :
    ∃ a b, StageResult (model rest) limits original9.surfaceBody candidate9.surfaceBody written9 s t a b := by
  simpa only [widthOriginal9_exact,widthCandidate9_exact,written9] using
    pairedAt9 rest limits s t 131072 (Nat.le_refl _) cap_vmul cap_candidate_vmul cap_vto_copy cap_candidate_vto_copy same0

#axiomsClean pairedAt9

#axiomsClean pairedStage9
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

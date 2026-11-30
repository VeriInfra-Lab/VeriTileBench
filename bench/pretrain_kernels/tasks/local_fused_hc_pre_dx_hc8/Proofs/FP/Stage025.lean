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

def widthOriginal25 (rows : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_5_ptr : RegionName := "vadd_5"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(vslice_backward_ptr) + ((((r25_z / $(65536)) % $(2)) * $(65536)) + (((r25_z / $(16)) % $(4096)) * $(16)) + (r25_z % $(16))), dtype=tl.float32) + tl.load($(vslice_backward_1_ptr) + ((((r25_z / $(65536)) % $(2)) * $(65536)) + (((r25_z / $(16)) % $(4096)) * $(16)) + (r25_z % $(16))), dtype=tl.float32))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(vadd_5_ptr) + r25_z, r25_value)
  }

theorem widthOriginal25_exact : widthOriginal25 131072=original25 := rfl

def runOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal25 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vslice_backward") (lower1 : 131072≤b "vslice_backward_1") (fit : rows≤131072) (out : rows≤b "vadd_5") :
    Safety.traceSafeList (model rest) b (widthOriginal25 rows).surfaceBody s := by
  simp [widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_5" ∨ rows ≤ i) :
    (runOriginal25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal25]
  exact DenseRoundtrip.dense_frame rows "vadd_5" _ _ r i outside

#axiomsClean safeOriginal25
#axiomsClean frameOriginal25

def widthCandidate25 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r25_z / $(65536)) % $(2)) * $(65536)) + (((r25_z / $(16)) % $(4096)) * $(16)) + (r25_z % $(16))), dtype=tl.float32) + tl.load($(candidate_vslice_backward_1_ptr) + ((((r25_z / $(65536)) % $(2)) * $(65536)) + (((r25_z / $(16)) % $(4096)) * $(16)) + (r25_z % $(16))), dtype=tl.float32))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(candidate_vadd_5_ptr) + r25_z, r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 131072=candidate25 := rfl

def runCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate25 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vslice_backward") (lower1 : 131072≤b "candidate_vslice_backward_1") (fit : rows≤131072) (out : rows≤b "candidate_vadd_5") :
    Safety.traceSafeList (model rest) b (widthCandidate25 rows).surfaceBody s := by
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_5" ∨ rows ≤ i) :
    (runCandidate25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate25]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_5" _ _ r i outside

#axiomsClean safeCandidate25
#axiomsClean frameCandidate25

theorem values25 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vslice_backward" off=t.mem "candidate_vslice_backward" off) (same1 : ∀ off, off<131072 → s.mem "vslice_backward_1" off=t.mem "candidate_vslice_backward_1" off)
    (j : Fin rows) :
    (runOriginal25 rest rows s).val.mem "vadd_5" j.val =
      (runCandidate25 rest rows t).val.mem "candidate_vadd_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal25,runCandidate25]
  rw [PointwiseScratch.dense_at rows "vadd_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values25

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written25 : RegionPair := ⟨"vadd_5","candidate_vadd_5",131072⟩

attribute [local irreducible] runOriginal25 runCandidate25 in
theorem pairedAt25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vslice_backward : 131072 ≤ limits "vslice_backward") (cap_vslice_backward_1 : 131072 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward : 131072 ≤ limits "candidate_vslice_backward") (cap_candidate_vslice_backward_1 : 131072 ≤ limits "candidate_vslice_backward_1") (cap_vadd_5 : 131072 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 131072 ≤ limits "candidate_vadd_5") (same0 : ∀ off, off < 131072 → s.mem "vslice_backward" off = t.mem "candidate_vslice_backward" off) (same1 : ∀ off, off < 131072 → s.mem "vslice_backward_1" off = t.mem "candidate_vslice_backward_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal25 rows).surfaceBody (widthCandidate25 rows).surfaceBody
      ⟨"vadd_5","candidate_vadd_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal25 rest rows s limits cap_vslice_backward cap_vslice_backward_1 fit (fit.trans cap_vadd_5)
  have rightSafe := safeCandidate25 rest rows t limits cap_candidate_vslice_backward cap_candidate_vslice_backward_1 fit (fit.trans cap_candidate_vadd_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal25 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate25 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_5" i=b.mem "candidate_vadd_5" i
    rw [ha,hb]
    exact values25 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal25 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate25 rest rows t r i outside

theorem pairedStage25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vslice_backward : 131072 ≤ limits "vslice_backward") (cap_vslice_backward_1 : 131072 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward : 131072 ≤ limits "candidate_vslice_backward") (cap_candidate_vslice_backward_1 : 131072 ≤ limits "candidate_vslice_backward_1") (cap_vadd_5 : 131072 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 131072 ≤ limits "candidate_vadd_5") (same0 : ∀ off, off < 131072 → s.mem "vslice_backward" off = t.mem "candidate_vslice_backward" off) (same1 : ∀ off, off < 131072 → s.mem "vslice_backward_1" off = t.mem "candidate_vslice_backward_1" off) :
    ∃ a b, StageResult (model rest) limits original25.surfaceBody candidate25.surfaceBody written25 s t a b := by
  simpa only [widthOriginal25_exact,widthCandidate25_exact,written25] using
    pairedAt25 rest limits s t 131072 (Nat.le_refl _) cap_vslice_backward cap_vslice_backward_1 cap_candidate_vslice_backward cap_candidate_vslice_backward_1 cap_vadd_5 cap_candidate_vadd_5 same0 same1

#axiomsClean pairedAt25

#axiomsClean pairedStage25
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

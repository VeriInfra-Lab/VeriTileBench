import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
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
  let vmul_9_ptr : RegionName := "vmul_9"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(vmul_9_ptr) + ((((r25_z / $(67108864)) % $(2)) * $(4096)) + ((r25_z / $(16384)) % $(4096))), dtype=tl.float32) / 16384.0)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(vdiv_ptr) + r25_z, r25_value)
  }

theorem widthOriginal25_exact : widthOriginal25 134217728=original25 := rfl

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
    (lower0 : 8192≤b "vmul_9") (fit : rows≤134217728) (out : rows≤b "vdiv") :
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

theorem frameOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv" ∨ rows ≤ i) :
    (runOriginal25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal25]
  exact DenseRoundtrip.dense_frame rows "vdiv" _ _ r i outside

#axiomsClean safeOriginal25
#axiomsClean frameOriginal25

def widthCandidate25 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(candidate_vmul_9_ptr) + ((((r25_z / $(67108864)) % $(2)) * $(4096)) + ((r25_z / $(16384)) % $(4096))), dtype=tl.float32) / 16384.0)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(candidate_vdiv_ptr) + r25_z, r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 134217728=candidate25 := rfl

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
    (lower0 : 8192≤b "candidate_vmul_9") (fit : rows≤134217728) (out : rows≤b "candidate_vdiv") :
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

theorem frameCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv" ∨ rows ≤ i) :
    (runCandidate25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate25]
  exact DenseRoundtrip.dense_frame rows "candidate_vdiv" _ _ r i outside

#axiomsClean safeCandidate25
#axiomsClean frameCandidate25

theorem values25 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<8192 → s.mem "vmul_9" off=t.mem "candidate_vmul_9" off)
    (j : Fin rows) :
    (runOriginal25 rest rows s).val.mem "vdiv" j.val =
      (runCandidate25 rest rows t).val.mem "candidate_vdiv" j.val := by
  have inside := j.isLt
  simp only [runOriginal25,runCandidate25]
  rw [PointwiseScratch.dense_at rows "vdiv" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vdiv" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values25

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written25 : RegionPair := ⟨"vdiv","candidate_vdiv",134217728⟩

attribute [local irreducible] runOriginal25 runCandidate25 in
theorem pairedAt25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vmul_9 : 8192 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 8192 ≤ limits "candidate_vmul_9") (cap_vdiv : 134217728 ≤ limits "vdiv") (cap_candidate_vdiv : 134217728 ≤ limits "candidate_vdiv") (same0 : ∀ off, off < 8192 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal25 rows).surfaceBody (widthCandidate25 rows).surfaceBody
      ⟨"vdiv","candidate_vdiv",rows⟩ s t a b := by
  have leftSafe := safeOriginal25 rest rows s limits cap_vmul_9 fit (fit.trans cap_vdiv)
  have rightSafe := safeCandidate25 rest rows t limits cap_candidate_vmul_9 fit (fit.trans cap_candidate_vdiv)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal25 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate25 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv" i=b.mem "candidate_vdiv" i
    rw [ha,hb]
    exact values25 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal25 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate25 rest rows t r i outside

theorem pairedStage25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_9 : 8192 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 8192 ≤ limits "candidate_vmul_9") (cap_vdiv : 134217728 ≤ limits "vdiv") (cap_candidate_vdiv : 134217728 ≤ limits "candidate_vdiv") (same0 : ∀ off, off < 8192 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits original25.surfaceBody candidate25.surfaceBody written25 s t a b := by
  simpa only [widthOriginal25_exact,widthCandidate25_exact,written25] using
    pairedAt25 rest limits s t 134217728 (Nat.le_refl _) cap_vmul_9 cap_candidate_vmul_9 cap_vdiv cap_candidate_vdiv same0

#axiomsClean pairedAt25

#axiomsClean pairedStage25
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

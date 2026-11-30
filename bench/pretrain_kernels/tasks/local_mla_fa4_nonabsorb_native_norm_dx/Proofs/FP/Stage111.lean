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

def widthOriginal111 (rows : Nat) : ComputeKernel :=
  let vneg_ptr : RegionName := "vneg"
  let vmul_25_ptr : RegionName := "vmul_25"
  triton {
    r111_z = tl.arange($(rows))
    r111_value = (tl.load($(vneg_ptr) + ((((r111_z / $(4096)) % $(2)) * $(4096)) + (((r111_z / $(32)) % $(128)) * $(32)) + (r111_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r111_value = r111_value.to(tl.bfloat16)
    r111_value = tl.broadcast_to(r111_value, [$(rows)])
    tl.store($(vmul_25_ptr) + r111_z, r111_value)
  }

theorem widthOriginal111_exact : widthOriginal111 8192=original111 := rfl

def runOriginal111 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal111 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal111,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal111 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vneg") (fit : rows≤8192) (out : rows≤b "vmul_25") :
    Safety.traceSafeList (model rest) b (widthOriginal111 rows).surfaceBody s := by
  simp [widthOriginal111,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal111 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_25" ∨ rows ≤ i) :
    (runOriginal111 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal111]
  exact DenseRoundtrip.dense_frame rows "vmul_25" _ _ r i outside

#axiomsClean safeOriginal111
#axiomsClean frameOriginal111

def widthCandidate111 (rows : Nat) : ComputeKernel :=
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  triton {
    r111_z = tl.arange($(rows))
    r111_value = (tl.load($(candidate_vneg_ptr) + ((((r111_z / $(4096)) % $(2)) * $(4096)) + (((r111_z / $(32)) % $(128)) * $(32)) + (r111_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r111_value = r111_value.to(tl.bfloat16)
    r111_value = tl.broadcast_to(r111_value, [$(rows)])
    tl.store($(candidate_vmul_25_ptr) + r111_z, r111_value)
  }

theorem widthCandidate111_exact : widthCandidate111 8192=candidate111 := rfl

def runCandidate111 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate111 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate111,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate111 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vneg") (fit : rows≤8192) (out : rows≤b "candidate_vmul_25") :
    Safety.traceSafeList (model rest) b (widthCandidate111 rows).surfaceBody s := by
  simp [widthCandidate111,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate111 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_25" ∨ rows ≤ i) :
    (runCandidate111 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate111]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_25" _ _ r i outside

#axiomsClean safeCandidate111
#axiomsClean frameCandidate111

theorem values111 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vneg" off=t.mem "candidate_vneg" off)
    (j : Fin rows) :
    (runOriginal111 rest rows s).val.mem "vmul_25" j.val =
      (runCandidate111 rest rows t).val.mem "candidate_vmul_25" j.val := by
  have inside := j.isLt
  simp only [runOriginal111,runCandidate111]
  rw [PointwiseScratch.dense_at rows "vmul_25" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_25" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values111

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written111 : RegionPair := ⟨"vmul_25","candidate_vmul_25",8192⟩

attribute [local irreducible] runOriginal111 runCandidate111 in
theorem pairedAt111 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vneg : 8192 ≤ limits "vneg") (cap_candidate_vneg : 8192 ≤ limits "candidate_vneg") (cap_vmul_25 : 8192 ≤ limits "vmul_25") (cap_candidate_vmul_25 : 8192 ≤ limits "candidate_vmul_25") (same0 : ∀ off, off < 8192 → s.mem "vneg" off = t.mem "candidate_vneg" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal111 rows).surfaceBody (widthCandidate111 rows).surfaceBody
      ⟨"vmul_25","candidate_vmul_25",rows⟩ s t a b := by
  have leftSafe := safeOriginal111 rest rows s limits cap_vneg fit (fit.trans cap_vmul_25)
  have rightSafe := safeCandidate111 rest rows t limits cap_candidate_vneg fit (fit.trans cap_candidate_vmul_25)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal111 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate111 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_25" i=b.mem "candidate_vmul_25" i
    rw [ha,hb]
    exact values111 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal111 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate111 rest rows t r i outside

theorem pairedStage111 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vneg : 8192 ≤ limits "vneg") (cap_candidate_vneg : 8192 ≤ limits "candidate_vneg") (cap_vmul_25 : 8192 ≤ limits "vmul_25") (cap_candidate_vmul_25 : 8192 ≤ limits "candidate_vmul_25") (same0 : ∀ off, off < 8192 → s.mem "vneg" off = t.mem "candidate_vneg" off) :
    ∃ a b, StageResult (model rest) limits original111.surfaceBody candidate111.surfaceBody written111 s t a b := by
  simpa only [widthOriginal111_exact,widthCandidate111_exact,written111] using
    pairedAt111 rest limits s t 8192 (Nat.le_refl _) cap_vneg cap_candidate_vneg cap_vmul_25 cap_candidate_vmul_25 same0

#axiomsClean pairedAt111

#axiomsClean pairedStage111
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

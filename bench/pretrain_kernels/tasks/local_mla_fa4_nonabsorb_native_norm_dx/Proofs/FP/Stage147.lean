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

def widthOriginal147 (rows : Nat) : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vto_copy_34_ptr : RegionName := "vto_copy_34"
  let vmul_38_ptr : RegionName := "vmul_38"
  triton {
    r147_z = tl.arange($(rows))
    r147_value = (tl.load($(vto_copy_34_ptr) + ((((r147_z / $(32768)) % $(2)) * $(32768)) + (((r147_z / $(256)) % $(128)) * $(256)) + (r147_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(vto_copy_1_ptr) + (r147_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r147_value = r147_value.to(tl.float32)
    r147_value = tl.broadcast_to(r147_value, [$(rows)])
    tl.store($(vmul_38_ptr) + r147_z, r147_value)
  }

theorem widthOriginal147_exact : widthOriginal147 65536=original147 := rfl

def runOriginal147 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal147 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal147 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_34") (lower1 : 256≤b "vto_copy_1") (fit : rows≤65536) (out : rows≤b "vmul_38") :
    Safety.traceSafeList (model rest) b (widthOriginal147 rows).surfaceBody s := by
  simp [widthOriginal147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal147 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_38" ∨ rows ≤ i) :
    (runOriginal147 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal147]
  exact DenseRoundtrip.dense_frame rows "vmul_38" _ _ r i outside

#axiomsClean safeOriginal147
#axiomsClean frameOriginal147

def widthCandidate147 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  triton {
    r147_z = tl.arange($(rows))
    r147_value = (tl.load($(candidate_vto_copy_34_ptr) + ((((r147_z / $(32768)) % $(2)) * $(32768)) + (((r147_z / $(256)) % $(128)) * $(256)) + (r147_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_1_ptr) + (r147_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r147_value = r147_value.to(tl.float32)
    r147_value = tl.broadcast_to(r147_value, [$(rows)])
    tl.store($(candidate_vmul_38_ptr) + r147_z, r147_value)
  }

theorem widthCandidate147_exact : widthCandidate147 65536=candidate147 := rfl

def runCandidate147 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate147 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate147 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_34") (lower1 : 256≤b "candidate_vto_copy_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_38") :
    Safety.traceSafeList (model rest) b (widthCandidate147 rows).surfaceBody s := by
  simp [widthCandidate147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate147 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_38" ∨ rows ≤ i) :
    (runCandidate147 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate147]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_38" _ _ r i outside

#axiomsClean safeCandidate147
#axiomsClean frameCandidate147

theorem values147 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_34" off=t.mem "candidate_vto_copy_34" off) (same1 : ∀ off, off<256 → s.mem "vto_copy_1" off=t.mem "candidate_vto_copy_1" off)
    (j : Fin rows) :
    (runOriginal147 rest rows s).val.mem "vmul_38" j.val =
      (runCandidate147 rest rows t).val.mem "candidate_vmul_38" j.val := by
  have inside := j.isLt
  simp only [runOriginal147,runCandidate147]
  rw [PointwiseScratch.dense_at rows "vmul_38" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_38" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values147

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written147 : RegionPair := ⟨"vmul_38","candidate_vmul_38",65536⟩

attribute [local irreducible] runOriginal147 runCandidate147 in
theorem pairedAt147 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_34 : 65536 ≤ limits "vto_copy_34") (cap_vto_copy_1 : 256 ≤ limits "vto_copy_1") (cap_candidate_vto_copy_34 : 65536 ≤ limits "candidate_vto_copy_34") (cap_candidate_vto_copy_1 : 256 ≤ limits "candidate_vto_copy_1") (cap_vmul_38 : 65536 ≤ limits "vmul_38") (cap_candidate_vmul_38 : 65536 ≤ limits "candidate_vmul_38") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_34" off = t.mem "candidate_vto_copy_34" off) (same1 : ∀ off, off < 256 → s.mem "vto_copy_1" off = t.mem "candidate_vto_copy_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal147 rows).surfaceBody (widthCandidate147 rows).surfaceBody
      ⟨"vmul_38","candidate_vmul_38",rows⟩ s t a b := by
  have leftSafe := safeOriginal147 rest rows s limits cap_vto_copy_34 cap_vto_copy_1 fit (fit.trans cap_vmul_38)
  have rightSafe := safeCandidate147 rest rows t limits cap_candidate_vto_copy_34 cap_candidate_vto_copy_1 fit (fit.trans cap_candidate_vmul_38)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal147 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate147 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_38" i=b.mem "candidate_vmul_38" i
    rw [ha,hb]
    exact values147 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal147 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate147 rest rows t r i outside

theorem pairedStage147 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_34 : 65536 ≤ limits "vto_copy_34") (cap_vto_copy_1 : 256 ≤ limits "vto_copy_1") (cap_candidate_vto_copy_34 : 65536 ≤ limits "candidate_vto_copy_34") (cap_candidate_vto_copy_1 : 256 ≤ limits "candidate_vto_copy_1") (cap_vmul_38 : 65536 ≤ limits "vmul_38") (cap_candidate_vmul_38 : 65536 ≤ limits "candidate_vmul_38") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_34" off = t.mem "candidate_vto_copy_34" off) (same1 : ∀ off, off < 256 → s.mem "vto_copy_1" off = t.mem "candidate_vto_copy_1" off) :
    ∃ a b, StageResult (model rest) limits original147.surfaceBody candidate147.surfaceBody written147 s t a b := by
  simpa only [widthOriginal147_exact,widthCandidate147_exact,written147] using
    pairedAt147 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_34 cap_vto_copy_1 cap_candidate_vto_copy_34 cap_candidate_vto_copy_1 cap_vmul_38 cap_candidate_vmul_38 same0 same1

#axiomsClean pairedAt147

#axiomsClean pairedStage147
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

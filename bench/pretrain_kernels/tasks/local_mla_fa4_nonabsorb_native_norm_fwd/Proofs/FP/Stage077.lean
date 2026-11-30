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

def widthOriginal77 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vmm_3_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal77_exact : widthOriginal77 131072=original77 := rfl

def runOriginal77 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal77 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal77 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmm_3") (fit : rows≤131072) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal77 rows).surfaceBody s := by
  simp [widthOriginal77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal77 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal77 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal77]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal77
#axiomsClean frameOriginal77

def widthCandidate77 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vmm_3_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate77_exact : widthCandidate77 131072=candidate77 := rfl

def runCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate77 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmm_3") (fit : rows≤131072) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate77 rows).surfaceBody s := by
  simp [widthCandidate77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate77 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate77]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate77
#axiomsClean frameCandidate77

theorem values77 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmm_3" off=t.mem "candidate_vmm_3" off)
    (j : Fin rows) :
    (runOriginal77 rest rows s).val.mem "out" j.val =
      (runCandidate77 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal77,runCandidate77]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values77

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written77 : RegionPair := ⟨"out","out",131072⟩

attribute [local irreducible] runOriginal77 runCandidate77 in
theorem pairedAt77 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmm_3 : 131072 ≤ limits "vmm_3") (cap_candidate_vmm_3 : 131072 ≤ limits "candidate_vmm_3") (cap_out : 131072 ≤ limits "out") (same0 : ∀ off, off < 131072 → s.mem "vmm_3" off = t.mem "candidate_vmm_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal77 rows).surfaceBody (widthCandidate77 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal77 rest rows s limits cap_vmm_3 fit (fit.trans cap_out)
  have rightSafe := safeCandidate77 rest rows t limits cap_candidate_vmm_3 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal77 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate77 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values77 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal77 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate77 rest rows t r i outside

theorem pairedStage77 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_3 : 131072 ≤ limits "vmm_3") (cap_candidate_vmm_3 : 131072 ≤ limits "candidate_vmm_3") (cap_out : 131072 ≤ limits "out") (same0 : ∀ off, off < 131072 → s.mem "vmm_3" off = t.mem "candidate_vmm_3" off) :
    ∃ a b, StageResult (model rest) limits original77.surfaceBody candidate77.surfaceBody written77 s t a b := by
  simpa only [widthOriginal77_exact,widthCandidate77_exact,written77] using
    pairedAt77 rest limits s t 131072 (Nat.le_refl _) cap_vmm_3 cap_candidate_vmm_3 cap_out same0

#axiomsClean pairedAt77

#axiomsClean pairedStage77
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

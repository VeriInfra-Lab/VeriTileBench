import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal11 (rows : Nat) : ComputeKernel :=
  let vsin_ptr : RegionName := "vsin"
  let vmul_4_ptr : RegionName := "vmul_4"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = (tl.load($(vsin_ptr) + ((((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.float32) * 1.0)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(vmul_4_ptr) + r11_z, r11_value)
  }

theorem widthOriginal11_exact : widthOriginal11 16384=original11 := rfl

def runOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vsin") (fit : rows≤16384) (out : rows≤b "vmul_4") :
    Safety.traceSafeList (model rest) b (widthOriginal11 rows).surfaceBody s := by
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_4" ∨ rows ≤ i) :
    (runOriginal11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal11]
  exact DenseRoundtrip.dense_frame rows "vmul_4" _ _ r i outside

#axiomsClean safeOriginal11
#axiomsClean frameOriginal11

def widthCandidate10 (rows : Nat) : ComputeKernel :=
  let candidate_vsin_ptr : RegionName := "candidate_vsin"
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = (tl.load($(candidate_vsin_ptr) + ((((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32) * 1.0)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(candidate_vmul_4_ptr) + r10_z, r10_value)
  }

theorem widthCandidate10_exact : widthCandidate10 16384=candidate10 := rfl

def runCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vsin") (fit : rows≤16384) (out : rows≤b "candidate_vmul_4") :
    Safety.traceSafeList (model rest) b (widthCandidate10 rows).surfaceBody s := by
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_4" ∨ rows ≤ i) :
    (runCandidate10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate10]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_4" _ _ r i outside

#axiomsClean safeCandidate10
#axiomsClean frameCandidate10


theorem balanced11 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤16384) (same : ∀ off, off<16384 → s.mem "vsin" off=t.mem "candidate_vsin" off) (j : Fin rows) :
    (runOriginal11 rest rows s).val.mem "vmul_4" j.val =
      (runCandidate10 rest rows t).val.mem "candidate_vmul_4" j.val := by
  simp only [runOriginal11,runCandidate10]
  rw [PointwiseScratch.dense_at rows "vmul_4" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vmul_4" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal11 runCandidate10 in
theorem paired11At (rest : Algebra Word) (rows : Nat) (fit : rows≤16384)
    (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vsin") (srcB : 16384≤b "candidate_vsin")
    (dstA : rows≤b "vmul_4") (dstB : rows≤b "candidate_vmul_4") (same : ∀ off, off<16384 → s.mem "vsin" off=t.mem "candidate_vsin" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal11 rows).surfaceBody
      (widthCandidate10 rows).surfaceBody ⟨"vmul_4","candidate_vmul_4",rows⟩ s t x y := by
  let a := runOriginal11 rest rows s
  let z := runCandidate10 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal11 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate10 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced11 rest rows s t fit same ⟨j,h⟩),
    frameOriginal11 rest rows s,frameCandidate10 rest rows t⟩

theorem paired11 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vsin") (srcB : 16384≤b "candidate_vsin")
    (dstA : 16384≤b "vmul_4") (dstB : 16384≤b "candidate_vmul_4") (same : ∀ off, off<16384 → s.mem "vsin" off=t.mem "candidate_vsin" off) :
    ∃ x y, StageResult (model rest) b original11.surfaceBody candidate10.surfaceBody
      ⟨"vmul_4","candidate_vmul_4",16384⟩ s t x y := by
  rw [←widthOriginal11_exact,←widthCandidate10_exact]
  exact paired11At rest 16384 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired11

end
end VeriTile.Triton.FP.RopeLayout.Forward

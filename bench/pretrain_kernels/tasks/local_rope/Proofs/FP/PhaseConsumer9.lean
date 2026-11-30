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

def widthOriginal9 (rows : Nat) : ComputeKernel :=
  let vcos_ptr : RegionName := "vcos"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(vcos_ptr) + ((((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) * 1.0)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vmul_3_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 16384=original9 := rfl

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
    (lower0 : 16384≤b "vcos") (fit : rows≤16384) (out : rows≤b "vmul_3") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vmul_3" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vmul_3" _ _ r i outside

#axiomsClean safeOriginal9
#axiomsClean frameOriginal9

def widthCandidate8 (rows : Nat) : ComputeKernel :=
  let candidate_vcos_ptr : RegionName := "candidate_vcos"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(candidate_vcos_ptr) + ((((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.float32) * 1.0)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(candidate_vmul_3_ptr) + r8_z, r8_value)
  }

theorem widthCandidate8_exact : widthCandidate8 16384=candidate8 := rfl

def runCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vcos") (fit : rows≤16384) (out : rows≤b "candidate_vmul_3") :
    Safety.traceSafeList (model rest) b (widthCandidate8 rows).surfaceBody s := by
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_3" ∨ rows ≤ i) :
    (runCandidate8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate8]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_3" _ _ r i outside

#axiomsClean safeCandidate8
#axiomsClean frameCandidate8


theorem balanced9 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤16384) (same : ∀ off, off<16384 → s.mem "vcos" off=t.mem "candidate_vcos" off) (j : Fin rows) :
    (runOriginal9 rest rows s).val.mem "vmul_3" j.val =
      (runCandidate8 rest rows t).val.mem "candidate_vmul_3" j.val := by
  simp only [runOriginal9,runCandidate8]
  rw [PointwiseScratch.dense_at rows "vmul_3" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal9 runCandidate8 in
theorem paired9At (rest : Algebra Word) (rows : Nat) (fit : rows≤16384)
    (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vcos") (srcB : 16384≤b "candidate_vcos")
    (dstA : rows≤b "vmul_3") (dstB : rows≤b "candidate_vmul_3") (same : ∀ off, off<16384 → s.mem "vcos" off=t.mem "candidate_vcos" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal9 rows).surfaceBody
      (widthCandidate8 rows).surfaceBody ⟨"vmul_3","candidate_vmul_3",rows⟩ s t x y := by
  let a := runOriginal9 rest rows s
  let z := runCandidate8 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal9 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate8 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced9 rest rows s t fit same ⟨j,h⟩),
    frameOriginal9 rest rows s,frameCandidate8 rest rows t⟩

theorem paired9 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vcos") (srcB : 16384≤b "candidate_vcos")
    (dstA : 16384≤b "vmul_3") (dstB : 16384≤b "candidate_vmul_3") (same : ∀ off, off<16384 → s.mem "vcos" off=t.mem "candidate_vcos" off) :
    ∃ x y, StageResult (model rest) b original9.surfaceBody candidate8.surfaceBody
      ⟨"vmul_3","candidate_vmul_3",16384⟩ s t x y := by
  rw [←widthOriginal9_exact,←widthCandidate8_exact]
  exact paired9At rest 16384 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired9

end
end VeriTile.Triton.FP.RopeLayout.Forward

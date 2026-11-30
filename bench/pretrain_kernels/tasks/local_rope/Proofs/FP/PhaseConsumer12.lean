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

def widthOriginal12 (rows : Nat) : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = tl.load($(vmul_3_ptr) + ((((r12_z / $(128)) % $(128)) * $(128)) + (r12_z % $(128))), dtype=tl.float32)
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(vto_copy_3_ptr) + r12_z, r12_value)
  }

theorem widthOriginal12_exact : widthOriginal12 16384=original12 := rfl

def runOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vmul_3") (fit : rows≤16384) (out : rows≤b "vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthOriginal12 rows).surfaceBody s := by
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_3" ∨ rows ≤ i) :
    (runOriginal12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal12]
  exact DenseRoundtrip.dense_frame rows "vto_copy_3" _ _ r i outside

#axiomsClean safeOriginal12
#axiomsClean frameOriginal12

def widthCandidate11 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.load($(candidate_vmul_3_ptr) + ((((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.float32)
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vto_copy_2_ptr) + r11_z, r11_value)
  }

theorem widthCandidate11_exact : widthCandidate11 16384=candidate11 := rfl

def runCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vmul_3") (fit : rows≤16384) (out : rows≤b "candidate_vto_copy_2") :
    Safety.traceSafeList (model rest) b (widthCandidate11 rows).surfaceBody s := by
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_2" ∨ rows ≤ i) :
    (runCandidate11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate11]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_2" _ _ r i outside

#axiomsClean safeCandidate11
#axiomsClean frameCandidate11


theorem balanced12 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤16384) (same : ∀ off, off<16384 → s.mem "vmul_3" off=t.mem "candidate_vmul_3" off) (j : Fin rows) :
    (runOriginal12 rest rows s).val.mem "vto_copy_3" j.val =
      (runCandidate11 rest rows t).val.mem "candidate_vto_copy_2" j.val := by
  simp only [runOriginal12,runCandidate11]
  rw [PointwiseScratch.dense_at rows "vto_copy_3" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vto_copy_2" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal12 runCandidate11 in
theorem paired12At (rest : Algebra Word) (rows : Nat) (fit : rows≤16384)
    (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vmul_3") (srcB : 16384≤b "candidate_vmul_3")
    (dstA : rows≤b "vto_copy_3") (dstB : rows≤b "candidate_vto_copy_2") (same : ∀ off, off<16384 → s.mem "vmul_3" off=t.mem "candidate_vmul_3" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal12 rows).surfaceBody
      (widthCandidate11 rows).surfaceBody ⟨"vto_copy_3","candidate_vto_copy_2",rows⟩ s t x y := by
  let a := runOriginal12 rest rows s
  let z := runCandidate11 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal12 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate11 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced12 rest rows s t fit same ⟨j,h⟩),
    frameOriginal12 rest rows s,frameCandidate11 rest rows t⟩

theorem paired12 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 16384≤b "vmul_3") (srcB : 16384≤b "candidate_vmul_3")
    (dstA : 16384≤b "vto_copy_3") (dstB : 16384≤b "candidate_vto_copy_2") (same : ∀ off, off<16384 → s.mem "vmul_3" off=t.mem "candidate_vmul_3" off) :
    ∃ x y, StageResult (model rest) b original12.surfaceBody candidate11.surfaceBody
      ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ s t x y := by
  rw [←widthOriginal12_exact,←widthCandidate11_exact]
  exact paired12At rest 16384 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired12

end
end VeriTile.Triton.FP.RopeLayout.Forward

import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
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
  let vcos_1_ptr : RegionName := "vcos_1"
  let vmul_5_ptr : RegionName := "vmul_5"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(vcos_1_ptr) + ((((r9_z / $(8)) % $(128)) * $(8)) + (r9_z % $(8))), dtype=tl.float32) * 1.25)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vmul_5_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 1024=original9 := rfl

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
    (lower0 : 1024≤b "vcos_1") (fit : rows≤1024) (out : rows≤b "vmul_5") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vmul_5" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vmul_5" _ _ r i outside

#axiomsClean safeOriginal9
#axiomsClean frameOriginal9

def widthCandidate8 (rows : Nat) : ComputeKernel :=
  let candidate_vcos_ptr : RegionName := "candidate_vcos"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(candidate_vcos_ptr) + ((((r8_z / $(8)) % $(128)) * $(8)) + (r8_z % $(8))), dtype=tl.float32) * 1.25)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(candidate_vmul_2_ptr) + r8_z, r8_value)
  }

theorem widthCandidate8_exact : widthCandidate8 1024=candidate8 := rfl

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
    (lower0 : 1024≤b "candidate_vcos") (fit : rows≤1024) (out : rows≤b "candidate_vmul_2") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_2" ∨ rows ≤ i) :
    (runCandidate8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate8]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_2" _ _ r i outside

#axiomsClean safeCandidate8
#axiomsClean frameCandidate8


theorem balanced9 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤1024) (same : ∀ off, off<1024 → s.mem "vcos_1" off=t.mem "candidate_vcos" off) (j : Fin rows) :
    (runOriginal9 rest rows s).val.mem "vmul_5" j.val =
      (runCandidate8 rest rows t).val.mem "candidate_vmul_2" j.val := by
  simp only [runOriginal9,runCandidate8]
  rw [PointwiseScratch.dense_at rows "vmul_5" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vmul_2" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal9 runCandidate8 in
theorem paired9At (rest : Algebra Word) (rows : Nat) (fit : rows≤1024)
    (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vcos_1") (srcB : 1024≤b "candidate_vcos")
    (dstA : rows≤b "vmul_5") (dstB : rows≤b "candidate_vmul_2") (same : ∀ off, off<1024 → s.mem "vcos_1" off=t.mem "candidate_vcos" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal9 rows).surfaceBody
      (widthCandidate8 rows).surfaceBody ⟨"vmul_5","candidate_vmul_2",rows⟩ s t x y := by
  let a := runOriginal9 rest rows s
  let z := runCandidate8 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal9 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate8 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced9 rest rows s t fit same ⟨j,h⟩),
    frameOriginal9 rest rows s,frameCandidate8 rest rows t⟩

theorem paired9 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vcos_1") (srcB : 1024≤b "candidate_vcos")
    (dstA : 1024≤b "vmul_5") (dstB : 1024≤b "candidate_vmul_2") (same : ∀ off, off<1024 → s.mem "vcos_1" off=t.mem "candidate_vcos" off) :
    ∃ x y, StageResult (model rest) b original9.surfaceBody candidate8.surfaceBody
      ⟨"vmul_5","candidate_vmul_2",1024⟩ s t x y := by
  rw [←widthOriginal9_exact,←widthCandidate8_exact]
  exact paired9At rest 1024 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired9

end
end VeriTile.Triton.FP.MLARotary.Prefix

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

def widthOriginal11 (rows : Nat) : ComputeKernel :=
  let vsin_1_ptr : RegionName := "vsin_1"
  let vmul_6_ptr : RegionName := "vmul_6"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = (tl.load($(vsin_1_ptr) + ((((r11_z / $(8)) % $(128)) * $(8)) + (r11_z % $(8))), dtype=tl.float32) * 1.25)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(vmul_6_ptr) + r11_z, r11_value)
  }

theorem widthOriginal11_exact : widthOriginal11 1024=original11 := rfl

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
    (lower0 : 1024≤b "vsin_1") (fit : rows≤1024) (out : rows≤b "vmul_6") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vmul_6" ∨ rows ≤ i) :
    (runOriginal11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal11]
  exact DenseRoundtrip.dense_frame rows "vmul_6" _ _ r i outside

#axiomsClean safeOriginal11
#axiomsClean frameOriginal11

def widthCandidate12 (rows : Nat) : ComputeKernel :=
  let candidate_vsin_ptr : RegionName := "candidate_vsin"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = (tl.load($(candidate_vsin_ptr) + ((((r12_z / $(8)) % $(128)) * $(8)) + (r12_z % $(8))), dtype=tl.float32) * 1.25)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(candidate_vmul_3_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 1024=candidate12 := rfl

def runCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1024≤b "candidate_vsin") (fit : rows≤1024) (out : rows≤b "candidate_vmul_3") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_3" ∨ rows ≤ i) :
    (runCandidate12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_3" _ _ r i outside

#axiomsClean safeCandidate12
#axiomsClean frameCandidate12


theorem balanced11 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤1024) (same : ∀ off, off<1024 → s.mem "vsin_1" off=t.mem "candidate_vsin" off) (j : Fin rows) :
    (runOriginal11 rest rows s).val.mem "vmul_6" j.val =
      (runCandidate12 rest rows t).val.mem "candidate_vmul_3" j.val := by
  simp only [runOriginal11,runCandidate12]
  rw [PointwiseScratch.dense_at rows "vmul_6" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal11 runCandidate12 in
theorem paired11At (rest : Algebra Word) (rows : Nat) (fit : rows≤1024)
    (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vsin_1") (srcB : 1024≤b "candidate_vsin")
    (dstA : rows≤b "vmul_6") (dstB : rows≤b "candidate_vmul_3") (same : ∀ off, off<1024 → s.mem "vsin_1" off=t.mem "candidate_vsin" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal11 rows).surfaceBody
      (widthCandidate12 rows).surfaceBody ⟨"vmul_6","candidate_vmul_3",rows⟩ s t x y := by
  let a := runOriginal11 rest rows s
  let z := runCandidate12 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal11 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate12 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced11 rest rows s t fit same ⟨j,h⟩),
    frameOriginal11 rest rows s,frameCandidate12 rest rows t⟩

theorem paired11 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vsin_1") (srcB : 1024≤b "candidate_vsin")
    (dstA : 1024≤b "vmul_6") (dstB : 1024≤b "candidate_vmul_3") (same : ∀ off, off<1024 → s.mem "vsin_1" off=t.mem "candidate_vsin" off) :
    ∃ x y, StageResult (model rest) b original11.surfaceBody candidate12.surfaceBody
      ⟨"vmul_6","candidate_vmul_3",1024⟩ s t x y := by
  rw [←widthOriginal11_exact,←widthCandidate12_exact]
  exact paired11At rest 1024 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired11

end
end VeriTile.Triton.FP.MLARotary.Prefix

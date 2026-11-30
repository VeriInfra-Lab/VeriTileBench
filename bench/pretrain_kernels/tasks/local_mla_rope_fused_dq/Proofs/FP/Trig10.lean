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

def widthOriginal10 (rows : Nat) : ComputeKernel :=
  let vcat_2_ptr : RegionName := "vcat_2"
  let vsin_1_ptr : RegionName := "vsin_1"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = tl.sin(tl.load($(vcat_2_ptr) + ((((r10_z / $(8)) % $(128)) * $(8)) + (r10_z % $(8))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(vsin_1_ptr) + r10_z, r10_value)
  }

theorem widthOriginal10_exact : widthOriginal10 1024=original10 := rfl

def runOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1024≤b "vcat_2") (fit : rows≤1024) (out : rows≤b "vsin_1") :
    Safety.traceSafeList (model rest) b (widthOriginal10 rows).surfaceBody s := by
  simp [widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsin_1" ∨ rows ≤ i) :
    (runOriginal10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal10]
  exact DenseRoundtrip.dense_frame rows "vsin_1" _ _ r i outside

#axiomsClean safeOriginal10
#axiomsClean frameOriginal10

def widthCandidate11 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  let candidate_vsin_ptr : RegionName := "candidate_vsin"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.sin(tl.load($(candidate_vcat_1_ptr) + ((((r11_z / $(8)) % $(128)) * $(8)) + (r11_z % $(8))), dtype=tl.float32))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vsin_ptr) + r11_z, r11_value)
  }

theorem widthCandidate11_exact : widthCandidate11 1024=candidate11 := rfl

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
    (lower0 : 1024≤b "candidate_vcat_1") (fit : rows≤1024) (out : rows≤b "candidate_vsin") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsin" ∨ rows ≤ i) :
    (runCandidate11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate11]
  exact DenseRoundtrip.dense_frame rows "candidate_vsin" _ _ r i outside

#axiomsClean safeCandidate11
#axiomsClean frameCandidate11


theorem balanced10 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤1024) (same : ∀ off, off<1024 → s.mem "vcat_2" off=t.mem "candidate_vcat_1" off) (j : Fin rows) :
    (runOriginal10 rest rows s).val.mem "vsin_1" j.val =
      (runCandidate11 rest rows t).val.mem "candidate_vsin" j.val := by
  simp only [runOriginal10,runCandidate11]
  rw [PointwiseScratch.dense_at rows "vsin_1" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vsin" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal10 runCandidate11 in
theorem paired10At (rest : Algebra Word) (rows : Nat) (fit : rows≤1024)
    (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vcat_2") (srcB : 1024≤b "candidate_vcat_1")
    (dstA : rows≤b "vsin_1") (dstB : rows≤b "candidate_vsin") (same : ∀ off, off<1024 → s.mem "vcat_2" off=t.mem "candidate_vcat_1" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal10 rows).surfaceBody
      (widthCandidate11 rows).surfaceBody ⟨"vsin_1","candidate_vsin",rows⟩ s t x y := by
  let a := runOriginal10 rest rows s
  let z := runCandidate11 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal10 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate11 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced10 rest rows s t fit same ⟨j,h⟩),
    frameOriginal10 rest rows s,frameCandidate11 rest rows t⟩

theorem paired10 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 1024≤b "vcat_2") (srcB : 1024≤b "candidate_vcat_1")
    (dstA : 1024≤b "vsin_1") (dstB : 1024≤b "candidate_vsin") (same : ∀ off, off<1024 → s.mem "vcat_2" off=t.mem "candidate_vcat_1" off) :
    ∃ x y, StageResult (model rest) b original10.surfaceBody candidate11.surfaceBody
      ⟨"vsin_1","candidate_vsin",1024⟩ s t x y := by
  rw [←widthOriginal10_exact,←widthCandidate11_exact]
  exact paired10At rest 1024 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired10

end
end VeriTile.Triton.FP.MLARotary.Prefix

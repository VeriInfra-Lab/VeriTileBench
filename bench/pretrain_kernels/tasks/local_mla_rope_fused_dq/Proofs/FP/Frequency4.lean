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

def widthOriginal4 (rows : Nat) : ComputeKernel :=
  let vreciprocal_ptr : RegionName := "vreciprocal"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = (tl.load($(vreciprocal_ptr) + r4_z, dtype=tl.float32) * 1.0)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(vmul_ptr) + r4_z, r4_value)
  }

theorem widthOriginal4_exact : widthOriginal4 4=original4 := rfl

def runOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "vreciprocal") (fit : rows≤4) (out : rows≤b "vmul") :
    Safety.traceSafeList (model rest) b (widthOriginal4 rows).surfaceBody s := by
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul" ∨ rows ≤ i) :
    (runOriginal4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal4]
  exact DenseRoundtrip.dense_frame rows "vmul" _ _ r i outside

#axiomsClean safeOriginal4
#axiomsClean frameOriginal4

def widthCandidate4 (rows : Nat) : ComputeKernel :=
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = (tl.load($(candidate_vreciprocal_ptr) + r4_z, dtype=tl.float32) * 1.0)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(candidate_vmul_ptr) + r4_z, r4_value)
  }

theorem widthCandidate4_exact : widthCandidate4 4=candidate4 := rfl

def runCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "candidate_vreciprocal") (fit : rows≤4) (out : rows≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b (widthCandidate4 rows).surfaceBody s := by
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul" ∨ rows ≤ i) :
    (runCandidate4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate4]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul" _ _ r i outside

#axiomsClean safeCandidate4
#axiomsClean frameCandidate4


theorem balanced4 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤4) (same : ∀ off, off<4 → s.mem "vreciprocal" off=t.mem "candidate_vreciprocal" off) (j : Fin rows) :
    (runOriginal4 rest rows s).val.mem "vmul" j.val =
      (runCandidate4 rest rows t).val.mem "candidate_vmul" j.val := by
  simp only [runOriginal4,runCandidate4]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal4 runCandidate4 in
theorem paired4At (rest : Algebra Word) (rows : Nat) (fit : rows≤4)
    (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vreciprocal") (srcB : 4≤b "candidate_vreciprocal")
    (dstA : rows≤b "vmul") (dstB : rows≤b "candidate_vmul") (same : ∀ off, off<4 → s.mem "vreciprocal" off=t.mem "candidate_vreciprocal" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal4 rows).surfaceBody
      (widthCandidate4 rows).surfaceBody ⟨"vmul","candidate_vmul",rows⟩ s t x y := by
  let a := runOriginal4 rest rows s
  let z := runCandidate4 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal4 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate4 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced4 rest rows s t fit same ⟨j,h⟩),
    frameOriginal4 rest rows s,frameCandidate4 rest rows t⟩

theorem paired4 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vreciprocal") (srcB : 4≤b "candidate_vreciprocal")
    (dstA : 4≤b "vmul") (dstB : 4≤b "candidate_vmul") (same : ∀ off, off<4 → s.mem "vreciprocal" off=t.mem "candidate_vreciprocal" off) :
    ∃ x y, StageResult (model rest) b original4.surfaceBody candidate4.surfaceBody
      ⟨"vmul","candidate_vmul",4⟩ s t x y := by
  rw [←widthOriginal4_exact,←widthCandidate4_exact]
  exact paired4At rest 4 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired4

end
end VeriTile.Triton.FP.MLARotary.Prefix

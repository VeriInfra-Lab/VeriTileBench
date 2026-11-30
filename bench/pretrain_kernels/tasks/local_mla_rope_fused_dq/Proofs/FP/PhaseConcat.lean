import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PhaseInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model phaseBase castPosition int_position ordered_single_product)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vcat_2_ptr : RegionName := "vcat_2"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.where((r7_z % $(8)) < $(4), tl.load($(vbmm_ptr) + (((((r7_z % $(8)) - $(0)) % $(4)) * $(128)) + ((r7_z / $(8)) % $(128))), dtype=tl.float32), tl.load($(vbmm_ptr) + (((((r7_z % $(8)) - $(4)) % $(4)) * $(128)) + ((r7_z / $(8)) % $(128))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vcat_2_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 1024=original7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "vbmm") (fit : rows≤1024) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (model rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_2" ∨ rows ≤ i) :
    (runOriginal7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal7]
  exact DenseRoundtrip.dense_frame rows "vcat_2" _ _ r i outside

#axiomsClean safeOriginal7
#axiomsClean frameOriginal7


private theorem high_phase_mod (j : Nat) (h : 4 ≤ j % 8) :
    (j % 8 - 4) % 4 = j % 4 := by omega

theorem concatOriginal_at (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows) :
    (runOriginal7 rest rows s).val.mem "vcat_2" j.val =
      Cell.mk .real ((s.mem "vbmm" ((j.val%4)*128+(j.val/8%128))).read .real) := by
  simp only [runOriginal7]
  rw [PointwiseScratch.dense_at rows "vcat_2" _ _ _ j.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,

    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    ofFloat,toFloat]
  intro high
  rw [high_phase_mod j.val high]

#axiomsClean concatOriginal_at
def widthCandidate6 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = tl.where((r6_z % $(8)) < $(4), tl.load($(candidate_vmul_1_ptr) + ((((r6_z / $(8)) % $(128)) * $(4)) + (((r6_z % $(8)) - $(0)) % $(4))), dtype=tl.float32), tl.load($(candidate_vmul_1_ptr) + ((((r6_z / $(8)) % $(128)) * $(4)) + (((r6_z % $(8)) - $(4)) % $(4))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(candidate_vcat_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 1024=candidate6 := rfl

def runCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "candidate_vmul_1") (fit : rows≤1024) (out : rows≤b "candidate_vcat") :
    Safety.traceSafeList (model rest) b (widthCandidate6 rows).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat" ∨ rows ≤ i) :
    (runCandidate6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate6]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat" _ _ r i outside

#axiomsClean safeCandidate6
#axiomsClean frameCandidate6


theorem concatCandidate_at (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows) :
    (runCandidate6 rest rows s).val.mem "candidate_vcat" j.val =
      Cell.mk .real ((s.mem "candidate_vmul_1" ((j.val/8%128)*4+j.val%4)).read .real) := by
  simp only [runCandidate6]
  rw [PointwiseScratch.dense_at rows "candidate_vcat" _ _ _ j.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,

    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    ofFloat,toFloat]
  intro high
  rw [high_phase_mod j.val high]

#axiomsClean concatCandidate_at
end
end VeriTile.Triton.FP.MLARotary.Prefix

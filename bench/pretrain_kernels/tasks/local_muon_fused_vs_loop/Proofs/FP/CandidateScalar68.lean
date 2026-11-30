import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar68

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  triton {
    r68_z = tl.arange($(rows))
    r68_value = (tl.load($(candidate_vto_copy_4_ptr) + ((((r68_z / $(35904)) % $(3)) * $(35904)) + (((r68_z / $(cols)) % $(35904/cols)) * $(cols)) + (r68_z % $(cols))), dtype=tl.float32) * 0.9999)
    r68_value = r68_value.to(tl.float32)
    r68_value = tl.broadcast_to(r68_value, [$(rows)])
    tl.store($(candidate_vmul_15_ptr) + r68_z, r68_value)
  }

theorem narrow_source : (code 107712 136).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[68]! := rfl

theorem wide_source : (code 107712 264).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[68]! := rfl

def execute (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows cols).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (b : RegionName → Nat)
    (read0 : 107712 ≤ b "candidate_vto_copy_4")
    (out : rows ≤ b "candidate_vmul_15") :
    Safety.traceSafeList (model rest) b (code rows cols).surfaceBody s := by
  rcases layout with rfl | rfl <;>
    simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro j
    try have indexBound := j.isLt
    first
    | exact j.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vmul_15" ∨ rows ≤ i) :
    (execute rest rows cols s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_15" _ _ r i outside

theorem words (rest : Algebra Word) (rows : Nat) (cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (x0 : Word)
    (source0 : ∀ i < 107712, s.mem "candidate_vto_copy_4" i = Cell.mk .real x0)
    : ∀ i < rows, (execute rest rows cols s).val.mem "candidate_vmul_15" i =
      Cell.mk .real (store32 (FP.mul .ieeeValue x0.f32 (FP.round .fp32 .ieeeValue (9999 / 10000 : Rat)))) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_15" _ _ i inside]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, ofFloat, toFloat, Fin.val_mk]
  rw [source0 _ (CandidateInputCopy.input_address i cols layout)]
  try simp only [Cell.read_same]
  all_goals
    first
    | rfl
    | norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral,
        (show FloatDType.real ≠ .bf16 from by decide),
        (show FloatDType.fp32 ≠ .bf16 from by decide)] <;> rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar68

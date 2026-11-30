import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGramScale

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

inductive Factor where
  | unit
  | square
  | linear

def Factor.word : Factor → FP.Value .bf16
  | .unit => to16 (FP.Value.ofBits .fp32 0x3f800000)
  | .square => to16 (FP.round .fp32 .ieeeValue (20315 / 10000 : Rat))
  | .linear => to16 (FP.round .fp32 .ieeeValue (-4775 / 1000 : Rat))

def code (stem : String) (input output : RegionName) (rows : Nat) : Factor → ComputeKernel
  | .unit => muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = tl.load($(input) + ((((z / $(18496)) % $(3)) * $(18496)) + (((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16)
    v = v.to(tl.bfloat16)
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })
  | .square => muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = tl.load($(input) + ((((z / $(18496)) % $(3)) * $(18496)) + (((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.bfloat16) * tl.cast(2.0315, tl.bfloat16)
    v = v.to(tl.bfloat16)
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })
  | .linear => muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = tl.load($(input) + ((((z / $(18496)) % $(3)) * $(18496)) + (((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.bfloat16) * tl.cast(-4.775, tl.bfloat16)
    v = v.to(tl.bfloat16)
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })

structure Stage where
  number : Nat
  input : RegionName
  output : RegionName
  factor : Factor

def stages : List Stage := [
  ⟨13,"candidate_vbmm","candidate_vmul",.unit⟩,
  ⟨17,"candidate_vbmm_1","candidate_vmul_1",.square⟩,
  ⟨18,"candidate_vwhere","candidate_vmul_2",.linear⟩,
  ⟨24,"candidate_vbmm_2","candidate_vmul_3",.unit⟩,
  ⟨28,"candidate_vbmm_3","candidate_vmul_4",.square⟩,
  ⟨29,"candidate_vwhere_2","candidate_vmul_5",.linear⟩,
  ⟨35,"candidate_vbmm_4","candidate_vmul_6",.unit⟩,
  ⟨39,"candidate_vbmm_5","candidate_vmul_7",.square⟩,
  ⟨40,"candidate_vwhere_4","candidate_vmul_8",.linear⟩,
  ⟨46,"candidate_vbmm_6","candidate_vmul_9",.unit⟩,
  ⟨50,"candidate_vbmm_7","candidate_vmul_10",.square⟩,
  ⟨51,"candidate_vwhere_6","candidate_vmul_11",.linear⟩,
  ⟨57,"candidate_vbmm_8","candidate_vmul_12",.unit⟩,
  ⟨61,"candidate_vbmm_9","candidate_vmul_13",.square⟩,
  ⟨62,"candidate_vwhere_8","candidate_vmul_14",.linear⟩]

def stageCode (i : Fin stages.length) : ComputeKernel :=
  let stage := stages[i]
  code ("r" ++ toString stage.number) stage.input stage.output 55488 stage.factor

theorem narrow_source (i : Fin stages.length) :
    (stageCode i).surfaceBody = local_muon_fused_vs_loop.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode i).surfaceBody = local_muon_fused_vs_loop_wide.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices

theorem load_address (i : Nat) :
    (i / 18496 % 3) * 18496 + (i / 136 % 136) * 136 + i % 136 < 55488 := by omega

def execute (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows : Nat) (factor : Factor) (s : State Word) :
    {t : State Word // run (model rest) (code stem input output rows factor).surfaceBody s = some t} := by
  cases factor
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows : Nat) (factor : Factor) (s : State Word) (b : RegionName → Nat)
    (inputFit : 55488 ≤ b input) (outputFit : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (code stem input output rows factor).surfaceBody s := by
  cases factor <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals exact ⟨fun i => (load_address i.val).trans_le inputFit, fun i => i.isLt.trans_le outputFit⟩

theorem frame (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows : Nat) (factor : Factor) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ rows ≤ i) :
    (execute rest stem input output rows factor s).val.mem r i = s.mem r i := by
  cases factor <;> exact DenseRoundtrip.dense_frame rows output _ _ r i outside

theorem words (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows : Nat) (factor : Factor) (s : State Word) (word : FP.Value .bf16)
    (cells : ∀ i < 55488, s.mem input i = Cell.mk .bf16 (store16 word)) :
    ∀ i < rows, (execute rest stem input output rows factor s).val.mem output i =
      Cell.mk .bf16 (store16 (FP.mul .ieeeValue word factor.word)) := by
  intro i inside
  cases factor <;> simp only [execute]
  all_goals
    rw [PointwiseScratch.dense_at rows output _ _ i inside]
    try simp only [numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
      integralFloorDiv, ofFloat, toFloat, Fin.val_mk]
    rw [cells _ (load_address i), Cell.read_same]
    norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral,
      Factor.word, (show FloatDType.real ≠ .bf16 from by decide)] <;> rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGramScale

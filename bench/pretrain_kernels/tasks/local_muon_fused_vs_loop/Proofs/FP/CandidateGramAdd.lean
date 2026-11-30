import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramScale

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGramAdd

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Triton.FP.PermutePair (Word store16)

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def code (stem : String) (left right output : RegionName) (rows : Nat) : ComputeKernel :=
  muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = tl.load($(left) + ((((z / $(18496)) % $(3)) * $(18496)) + (((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.bfloat16) + tl.load($(right) + ((((z / $(18496)) % $(3)) * $(18496)) + (((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.bfloat16)
    v = v.to(tl.bfloat16)
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })

structure Stage where
  number : Nat
  left : RegionName
  right : RegionName
  output : RegionName

def stages : List Stage := [
  ⟨19,"candidate_vmul_1","candidate_vmul_2","candidate_vadd"⟩,
  ⟨30,"candidate_vmul_4","candidate_vmul_5","candidate_vadd_1"⟩,
  ⟨41,"candidate_vmul_7","candidate_vmul_8","candidate_vadd_2"⟩,
  ⟨52,"candidate_vmul_10","candidate_vmul_11","candidate_vadd_3"⟩,
  ⟨63,"candidate_vmul_13","candidate_vmul_14","candidate_vadd_4"⟩]

def stageCode (stage : Stage) : ComputeKernel :=
  code ("r" ++ toString stage.number) stage.left stage.right stage.output 55488

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody =
      local_muon_fused_vs_loop.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

def execute (rest : Algebra Word) (stem : String) (left right output : RegionName)
    (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code stem left right output rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (stem : String) (left right output : RegionName)
    (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (leftFit : 55488 ≤ b left) (rightFit : 55488 ≤ b right) (outputFit : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (code stem left right output rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  exact ⟨⟨fun i => (CandidateGramScale.load_address i.val).trans_le leftFit,
    fun i => (CandidateGramScale.load_address i.val).trans_le rightFit⟩, fun i => i.isLt.trans_le outputFit⟩

theorem frame (rest : Algebra Word) (stem : String) (left right output : RegionName)
    (rows : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ rows ≤ i) :
    (execute rest stem left right output rows s).val.mem r i = s.mem r i :=
  DenseRoundtrip.dense_frame rows output _ _ r i outside

theorem words (rest : Algebra Word) (stem : String) (left right output : RegionName)
    (rows : Nat) (s : State Word) (a b : FP.Value .bf16)
    (leftWords : ∀ i < 55488, s.mem left i = Cell.mk .bf16 (store16 a))
    (rightWords : ∀ i < 55488, s.mem right i = Cell.mk .bf16 (store16 b)) :
    ∀ i < rows, (execute rest stem left right output rows s).val.mem output i =
      Cell.mk .bf16 (store16 (FP.add .ieeeValue a b)) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try simp only [numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
    integralFloorDiv, ofFloat, toFloat, Fin.val_mk]
  rw [leftWords _ (CandidateGramScale.load_address i), rightWords _ (CandidateGramScale.load_address i)]
  simp only [Cell.read_same]
  rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGramAdd

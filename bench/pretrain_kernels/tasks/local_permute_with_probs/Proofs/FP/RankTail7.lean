import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Rank7

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

def sortPublishRun (rest : Algebra Word) (s : State Word)
    (values : Values Word .bool [1, 32768]) (ranks : Values Word .int [32768,32768])
    (ready : Rank7Ready s values ranks) :
    {t : State Word // run (model rest) blockCandidate71 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate71,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]
  rfl

theorem sortPublishSafe (rest : Algebra Word) (s : State Word)
    (values : Values Word .bool [1, 32768]) (ranks : Values Word .int [32768,32768])
    (ready : Rank7Ready s values ranks)
    (b : RegionName→Nat) (cap : 32768≤b "candidate_vsort_value") :
    Safety.traceSafeList (model rest) b blockCandidate71 s := by
  simp [blockCandidate71,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]
  intro i
  exact i.isLt.trans_le cap

theorem sortPublishFrame (rest : Algebra Word) (s : State Word)
    (values : Values Word .bool [1, 32768]) (ranks : Values Word .int [32768,32768])
    (ready : Rank7Ready s values ranks)
    (slot : RegionName) (i : Nat) (outside : slot≠"candidate_vsort_value" ∨ 32768 ≤ i) :
    (sortPublishRun rest s values ranks ready).val.mem slot i = s.mem slot i := by
  simp only [sortPublishRun]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vsort_value" _ _ slot i outside

attribute [local irreducible] rank7Start sortPublishRun in
theorem executeRank7 (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") (output : 32768≤b "candidate_vsort_value") :
    ∃ out, Trace (model rest) b (stageCandidate7.surfaceBody) s out ∧
      ∀ (slot : RegionName) (i : Nat), slot≠"candidate_vsort_value" ∨ 32768 ≤ i → out.mem slot i=s.mem slot i := by
  let setup := rank7Start rest s
  have starts : Trace (model rest) b blockCandidate70 s setup.val :=
    ⟨setup.property,rank7StartSafe rest s b cap⟩
  obtain ⟨ranked,step,⟨values,ranks,ready⟩,memory⟩ := rank7Loop rest setup.val b cap (rank7StartReady rest s)
  let out := sortPublishRun rest ranked values ranks ready
  have finish : Trace (model rest) b blockCandidate71 ranked out.val :=
    ⟨out.property,sortPublishSafe rest ranked values ranks ready b output⟩
  have first : setup.val.mem=s.mem := by unfold setup rank7Start; rfl
  refine ⟨out.val,?_,?_⟩
  · rw [piecesCandidate7]
    exact (starts.concat step).concat finish
  · intro slot i outside
    exact (sortPublishFrame rest ranked values ranks ready slot i outside).trans
      (congrArg (fun mem=>mem slot i) (memory.trans first))

#axiomsClean executeRank7

end
end VeriTile.Triton.FP.PermuteProbabilityPair

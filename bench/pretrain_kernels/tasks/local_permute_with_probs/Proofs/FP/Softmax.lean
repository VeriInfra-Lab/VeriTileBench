import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.foldl List.finRange

def softmaxWidth (rows : Nat) : ComputeKernel :=
  let source : RegionName := "candidate_vtopk_value"
  let output : RegionName := "candidate_vsoftmax"
  triton {
    r3_z = tl.arange($(rows))
    r3_lane = tl.arange($(6))
    r3_row_values = tl.load($(source) + ((((r3_z[:, None] / $(6)) % $(256)) * $(6)) + (r3_lane[None, :] % $(6))), dtype=tl.float32)
    r3_maximum = tl.max(r3_row_values, axis=1, keep_dims=true)
    r3_weights = tl.exp(r3_row_values - r3_maximum)
    r3_total = tl.sum(r3_weights, axis=1)
    r3_maximum = tl.max(r3_row_values, axis=1)
    r3_value = tl.exp(tl.load($(source) + ((((r3_z / $(6)) % $(256)) * $(6)) + (r3_z % $(6))), dtype=tl.float32) - r3_maximum) / r3_total
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(output) + r3_z, r3_value)
  }

theorem softmax_exact : softmaxWidth 1536=stageCandidate3 := rfl

def softmaxRun (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (softmaxWidth rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [softmaxWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,
    Option.bind,State.scatter_regs,integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem softmax_safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (input : 1536≤b "candidate_vtopk_value") (output : rows≤b "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) b (softmaxWidth rows).surfaceBody s := by
  simp [softmaxWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,
    Option.bind,State.scatter_regs,integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  constructor
  · intro i j
    change i.val/6%256*6+j.val%6 < b "candidate_vtopk_value"
    omega
  · constructor
    · intro i
      change i.val/6%256*6+i.val%6 < b "candidate_vtopk_value"
      omega
    · intro i
      exact i.isLt.trans_le output

private theorem zeroMax :
    (List.finRange 6).foldl (fun a _=>FP.MaximumExact.maximumValue a zero32)
      (FP.Value.infinity .fp32 Bool.true)=zero32 := by decide +kernel

private theorem unitSum :
    (List.finRange 6).foldl (fun a _=>FP.add .ieeeValue a one32) zero32=six32 := by decide +kernel

private theorem uniformMaximum {shape : TileShape} (a : Fin shape.length) (keep : Bool)
    (i : TileIndex (TileShape.reduceShape shape a keep)) :
    (reduceMax a keep (fun _=>store32 zero32) i).f32 =
      (List.finRange (TileShape.axisDim shape a)).foldl
        (fun acc _=>FP.MaximumExact.maximumValue acc zero32)
        (FP.Value.infinity .fp32 Bool.true) := rfl

private theorem store32_word (w : FP.Value .fp32) : (store32 w).f32=w := rfl

theorem softmax_read (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows)
    (uniform : ∀ k, (s.mem "candidate_vtopk_value" k).read .real=store32 zero32) :
    (softmaxRun rest rows s).val.mem "candidate_vsoftmax" i.val=Cell.mk .real (store32 uniform32) := by
  simp only [softmaxRun]
  rw [PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,ofFloat,toFloat,id_eq,uniform,
    uniformMaximum,reduceSum,store32_word,zeroMax,Function.comp_apply,uniformArithmetic.1,
    if_pos rfl,if_true,unitSum,VeriTile.Triton.FP.PermutePair.castZero,uniform32]
  all_goals rfl

theorem softmax_frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (j : Nat) (outside : r≠"candidate_vsoftmax" ∨ rows ≤ j) :
    (softmaxRun rest rows s).val.mem r j=s.mem r j := by
  simp only [softmaxRun]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax" _ _ r j outside

#axiomsClean softmax_exact
#axiomsClean softmax_safe
#axiomsClean softmax_read
#axiomsClean softmax_frame
end
end VeriTile.Triton.FP.PermuteProbabilityPair

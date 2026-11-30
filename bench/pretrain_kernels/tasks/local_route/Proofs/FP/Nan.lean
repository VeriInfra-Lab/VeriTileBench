import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 6200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def plainNanRun {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (plainNan d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [plainNan,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem plainNan_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (bounds : RegionName → Nat) (inside : 1≤bounds d.nan) :
    Safety.traceSafeList M bounds (plainNan d).surfaceBody s := by
  simp [plainNan,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  exact inside

theorem plainNan_frame {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.nan) (1 ≤ i)) :
    (plainNanRun M d s).val.mem r i=s.mem r i := by
  simp only [plainNanRun]
  apply State.scatter_frame
  rcases outside with other|after
  · exact Or.inl other
  · exact Or.inr (fun _ _ same=> (Nat.ne_of_gt after) same)

theorem plainNan_agree {α : Type} [Inhabited α] (M : Algebra α) (a b : Scratch) (s t : State α) :
    Agree 1 (plainNanRun M a s).val (plainNanRun M b t).val a.nan b.nan := by
  intro i
  simp only [plainNanRun]
  have singleton : TileShape.allIndices [1]=[(0,PUnit.unit)] := rfl
  have offset : i.val=0 := by omega
  simp only [singleton,List.foldl_cons,List.foldl_nil,offset,State.write_same]

theorem biased_nan_source (d : Scratch) :
    (biasedNan d).surfaceBody=(plainNan d).surfaceBody := rfl

#axiomsClean plainNan_safe
#axiomsClean plainNan_agree

end
end VeriTile.Triton.FP.RouterScratch

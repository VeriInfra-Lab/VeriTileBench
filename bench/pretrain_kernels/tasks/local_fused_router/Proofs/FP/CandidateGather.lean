import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.GatherSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def fusedGatherRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (fusedGatheredWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedGatheredWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem fusedGather_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (input : 32768≤b d.sigmoid) (index : 32768≤b d.sortedIndex)
    (output : n≤b d.gathered) : Safety.traceSafeList M b (fusedGatheredWidth n d).surfaceBody s := by
  simp [fusedGatheredWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le output)
    | (intro i; exact (selected_index_bound i.val).trans_le index)
    | (intro i; simpa [gatheredInputAddress,signedRest,selectedIndexAddress,integralMod,integralFloorDiv] using
        (gather_address_bound i.val ((s.mem d.sortedIndex (selectedIndexAddress i.val)).read .int)).trans_le input)

theorem fusedGather_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) (load : M.fp32Load=id) (i : Fin n) :
    (fusedGatherRun n M d s).val.mem d.gathered i.val=
      Cell.mk .real (M.cast (some .fp32) .real .real ((gatherSourceCell d s i.val).read .real)) := by
  simp only [fusedGatherRun]
  rw [dense_at n d.gathered _ _ i.val i.isLt]
  simp [gatherSourceCell,gatheredInputAddress,signedRest,selectedIndexAddress,
    numeric,numericLt,natLt,bop,ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,load]

theorem fusedGather_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.gathered) (n ≤ i)) :
    (fusedGatherRun n M d s).val.mem r i=s.mem r i := by
  simp only [fusedGatherRun]
  exact dense_frame n d.gathered _ _ r i outside

theorem fusedGather_agree {α : Type} [Inhabited α] (n : Nat) (M : Algebra α)
    (a b : Scratch) (s t : State α) (load : M.fp32Load=id)
    (inputs : Agree 32768 s t a.sigmoid b.sigmoid)
    (indices : Agree 32768 s t a.sortedIndex b.sortedIndex) :
    Agree n (fusedGatherRun n M a s).val (fusedGatherRun n M b t).val a.gathered b.gathered := by
  intro i
  rw [fusedGather_cell n M a s load i,fusedGather_cell n M b t load i]
  congr 2
  unfold gatherSourceCell
  have eqIndex := indices ⟨selectedIndexAddress i.val,selected_index_bound i.val⟩
  simp only [Fin.val_mk,eqIndex]
  exact congrArg (Cell.read .real) (inputs ⟨_,gather_address_bound _ _⟩)

#axiomsClean fusedGather_safe
#axiomsClean fusedGather_agree
end
end VeriTile.Triton.FP.RouterScratch

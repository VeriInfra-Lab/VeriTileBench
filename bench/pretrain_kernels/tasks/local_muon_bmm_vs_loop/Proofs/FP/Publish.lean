import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish

open VeriTile Triton FP.Structural FP.PointwiseScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthSource (width : Nat) (input : RegionName) : ComputeKernel :=
  let out : RegionName := "out"
  triton {
    z = tl.arange($(width))
    value = tl.load($(input) + ((((z / $(32768)) % $(4)) * $(32768)) + (((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(width)])
    tl.store($(out) + z, value)
  }

abbrev source := widthSource 131072

theorem original_source : (source "vselect_scatter_11").surfaceBody = StageSources.originalStages[100]! := rfl
theorem candidate_source : (source "candidate_vadd").surfaceBody = StageSources.candidateStages[22]! := rfl

def executeWidth (M : Algebra Carrier) (width : Nat) (input : RegionName) (s : State Carrier) :
    {t : State Carrier // run M (widthSource width input).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [widthSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,State.scatter_regs,
    integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply]
  rfl

abbrev execute (M : Algebra Carrier) := executeWidth M 131072

theorem address (i : Fin 131072) :
    i.val / 32768 % 4 * 32768 + i.val / 128 % 256 * 128 + i.val % 128 = i.val := by
  have bound := i.isLt
  omega

theorem safeWidth (M : Algebra Carrier) (width : Nat) (input : RegionName) (s : State Carrier)
    (bounds : RegionName → Nat) (fits : width ≤ 131072)
    (read : 131072 ≤ bounds input) (write : width ≤ bounds "out") :
    Safety.traceSafeList M bounds (widthSource width input).surfaceBody s := by
  simp [widthSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,TileShape.axisDim,Option.bind,Option.map,State.scatter_regs,
    integralMod,integralFloorDiv,ofFloat,toFloat,Function.comp_apply,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,
    Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  constructor
  · intro i
    have inside := i.isLt.trans_le fits
    rw [address ⟨i.val,inside⟩]
    exact inside.trans_le read
  · intro i
    exact i.isLt.trans_le write

theorem word_at (M : Algebra Carrier) (width : Nat) (input : RegionName) (s : State Carrier)
    (i : Fin width) (fits : width ≤ 131072) :
    (executeWidth M width input s).val.mem "out" i.val =
      Cell.mk .bf16 ((s.mem input i.val).read .bf16) := by
  have inside := i.isLt.trans_le fits
  have addressed := address ⟨i.val,inside⟩
  simp only [executeWidth]
  rw [dense_at width "out" _ _ i.val i.isLt]
  dsimp only at addressed ⊢
  rw [addressed]

theorem frame (M : Algebra Carrier) (width : Nat) (input : RegionName) (s : State Carrier)
    (r : RegionName) (i : Nat) (outside : r ≠ "out" ∨ width ≤ i) :
    (executeWidth M width input s).val.mem r i = s.mem r i := by
  simp only [executeWidth]
  exact FP.DenseRoundtrip.dense_frame width "out" _ _ r i outside

theorem trace (M : Algebra Carrier) (input : RegionName) (s : State Carrier) (bounds : RegionName → Nat)
    (read : 131072 ≤ bounds input) (write : 131072 ≤ bounds "out") :
    Trace M bounds (source input).surfaceBody s (execute M input s).val :=
  ⟨(execute M input s).property, safeWidth M 131072 input s bounds (Nat.le_refl _) read write⟩

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean trace
#axiomsClean word_at
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish

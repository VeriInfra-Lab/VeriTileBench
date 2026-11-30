import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.PlanFinish
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalValues

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] original0Execution original1Execution original2Execution original3Execution
attribute [local irreducible] original4Execution original5Execution original6Execution original7Execution
attribute [local irreducible] original8Execution
def originalHead (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    original0Plan rest,
    original1Plan rest,
    original2Plan rest,
    original3Plan rest,
    original4Plan rest,
    original5Plan rest,
    original6Plan rest,
    original7Plan rest,
    original8Plan rest
  ]

theorem original_head_word (rest : Algebra Word) (s : State Word)
    (hp : s.mem "parameter0" 0=Cell.mk .real negZero)
    (hx : s.mem "input0" 0=Cell.mk .bf16 posZero) :
    ((originalHead rest).execute s).finish.mem "vaddcdiv" 0=Cell.mk .real negZero := by
  let t0 := (original0Plan rest).execute s
  have h0 := original0_word rest (s) hx
  let t1 := (original1Plan rest).execute (t0.finish)
  have h1 := original1_word rest (t0.finish) ((t0.frame "parameter0" 0 (show ("parameter0" : RegionName) ∉ (["vto_copy"] : List RegionName) from by decide)).trans hp)
  let t2 := (original2Plan rest).execute (t1.finish)
  have h2 := original2_word rest (t1.finish) ((t1.frame "vto_copy" 0 (show ("vto_copy" : RegionName) ∉ (["vmul"] : List RegionName) from by decide)).trans h0)
  let t3 := (original3Plan rest).execute (t2.finish)
  have h3 := original3_word rest (t2.finish)
  let t4 := (original4Plan rest).execute (t3.finish)
  have h4 := original4_word rest (t3.finish) h3 ((t3.frame "vto_copy" 0 (show ("vto_copy" : RegionName) ∉ (["vmul_1"] : List RegionName) from by decide)).trans ((t2.frame "vto_copy" 0 (show ("vto_copy" : RegionName) ∉ (["vlerp"] : List RegionName) from by decide)).trans ((t1.frame "vto_copy" 0 (show ("vto_copy" : RegionName) ∉ (["vmul"] : List RegionName) from by decide)).trans h0)))
  let t5 := (original5Plan rest).execute (t4.finish)
  have h5 := original5_word rest (t4.finish) h4
  let t6 := (original6Plan rest).execute (t5.finish)
  have h6 := original6_word rest (t5.finish) h5
  let t7 := (original7Plan rest).execute (t6.finish)
  have h7 := original7_word rest (t6.finish) h6
  let t8 := (original8Plan rest).execute (t7.finish)
  have h8 := original8_word rest (t7.finish) ((t7.frame "vmul" 0 (show ("vmul" : RegionName) ∉ (["vadd"] : List RegionName) from by decide)).trans ((t6.frame "vmul" 0 (show ("vmul" : RegionName) ∉ (["vdiv"] : List RegionName) from by decide)).trans ((t5.frame "vmul" 0 (show ("vmul" : RegionName) ∉ (["vsqrt"] : List RegionName) from by decide)).trans ((t4.frame "vmul" 0 (show ("vmul" : RegionName) ∉ (["vaddcmul"] : List RegionName) from by decide)).trans ((t3.frame "vmul" 0 (show ("vmul" : RegionName) ∉ (["vmul_1"] : List RegionName) from by decide)).trans ((t2.frame "vmul" 0 (show ("vmul" : RegionName) ∉ (["vlerp"] : List RegionName) from by decide)).trans h1)))))) ((t7.frame "vlerp" 0 (show ("vlerp" : RegionName) ∉ (["vadd"] : List RegionName) from by decide)).trans ((t6.frame "vlerp" 0 (show ("vlerp" : RegionName) ∉ (["vdiv"] : List RegionName) from by decide)).trans ((t5.frame "vlerp" 0 (show ("vlerp" : RegionName) ∉ (["vsqrt"] : List RegionName) from by decide)).trans ((t4.frame "vlerp" 0 (show ("vlerp" : RegionName) ∉ (["vaddcmul"] : List RegionName) from by decide)).trans ((t3.frame "vlerp" 0 (show ("vlerp" : RegionName) ∉ (["vmul_1"] : List RegionName) from by decide)).trans h2))))) h7
  have states : Plan.StateSequence [
      original0Plan rest,
      original1Plan rest,
      original2Plan rest,
      original3Plan rest,
      original4Plan rest,
      original5Plan rest,
      original6Plan rest,
      original7Plan rest,
      original8Plan rest] s t8.finish := by
    refine .cons t0.finish rfl ?_
    refine .cons t1.finish rfl ?_
    refine .cons t2.finish rfl ?_
    refine .cons t3.finish rfl ?_
    refine .cons t4.finish rfl ?_
    refine .cons t5.finish rfl ?_
    refine .cons t6.finish rfl ?_
    refine .cons t7.finish rfl ?_
    refine .cons t8.finish rfl ?_
    exact .nil _
  have headState : ((originalHead rest).execute s).finish = t8.finish :=
    Plan.join_finish_of_states states
  exact (congrArg (fun state : State Word => state.mem "vaddcdiv" 0) headState).trans h8

#axiomsClean original_head_word

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

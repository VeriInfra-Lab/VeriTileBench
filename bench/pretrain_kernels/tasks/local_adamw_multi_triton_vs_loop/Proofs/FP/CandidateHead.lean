import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.PlanFinish
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateValues

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] candidate0Execution candidate1Execution candidate2Execution candidate3Execution
attribute [local irreducible] candidate4Execution candidate5Execution candidate6Execution candidate7Execution
attribute [local irreducible] candidate8Execution candidate9Execution candidate10Execution candidate11Execution
def candidateHead (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    candidate0Plan rest,
    candidate1Plan rest,
    candidate2Plan rest,
    candidate3Plan rest,
    candidate4Plan rest,
    candidate5Plan rest,
    candidate6Plan rest,
    candidate7Plan rest,
    candidate8Plan rest,
    candidate9Plan rest,
    candidate10Plan rest,
    candidate11Plan rest
  ]

theorem candidate_head_word (rest : Algebra Word) (s : State Word)
    (hp : s.mem "parameter0" 0=Cell.mk .real negZero)
    (hx : s.mem "input0" 0=Cell.mk .bf16 posZero) :
    ((candidateHead rest).execute s).finish.mem "candidate_vfma_6" 0=Cell.mk .real posZero := by
  let t0 := (candidate0Plan rest).execute s
  have h0 := candidate0_word rest (s) hx
  let t1 := (candidate1Plan rest).execute (t0.finish)
  have h1 := candidate1_word rest (t0.finish) ((t0.frame "parameter0" 0 (show ("parameter0" : RegionName) ∉ (["candidate_vto_copy"] : List RegionName) from by decide)).trans hp)
  let t2 := (candidate2Plan rest).execute (t1.finish)
  have h2 := candidate2_word rest (t1.finish) ((t1.frame "candidate_vto_copy" 0 (show ("candidate_vto_copy" : RegionName) ∉ (["candidate_vfma"] : List RegionName) from by decide)).trans h0)
  let t3 := (candidate3Plan rest).execute (t2.finish)
  have h3 := candidate3_word rest (t2.finish) h2
  let t4 := (candidate4Plan rest).execute (t3.finish)
  have h4 := candidate4_word rest (t3.finish) ((t3.frame "candidate_vto_copy" 0 (show ("candidate_vto_copy" : RegionName) ∉ (["candidate_vfma_1"] : List RegionName) from by decide)).trans ((t2.frame "candidate_vto_copy" 0 (show ("candidate_vto_copy" : RegionName) ∉ (["candidate_vsub"] : List RegionName) from by decide)).trans ((t1.frame "candidate_vto_copy" 0 (show ("candidate_vto_copy" : RegionName) ∉ (["candidate_vfma"] : List RegionName) from by decide)).trans h0)))
  let t5 := (candidate5Plan rest).execute (t4.finish)
  have h5 := candidate5_word rest (t4.finish)
  let t6 := (candidate6Plan rest).execute (t5.finish)
  have h6 := candidate6_word rest (t5.finish) ((t5.frame "candidate_vfma_2" 0 (show ("candidate_vfma_2" : RegionName) ∉ (["candidate_vfma_3"] : List RegionName) from by decide)).trans h4) h5
  let t7 := (candidate7Plan rest).execute (t6.finish)
  have h7 := candidate7_word rest (t6.finish) h6
  let t8 := (candidate8Plan rest).execute (t7.finish)
  have h8 := candidate8_word rest (t7.finish) h7
  let t9 := (candidate9Plan rest).execute (t8.finish)
  have h9 := candidate9_word rest (t8.finish) h8
  let t10 := (candidate10Plan rest).execute (t9.finish)
  have h10 := candidate10_word rest (t9.finish) ((t9.frame "candidate_vfma_1" 0 (show ("candidate_vfma_1" : RegionName) ∉ (["candidate_vadd"] : List RegionName) from by decide)).trans ((t8.frame "candidate_vfma_1" 0 (show ("candidate_vfma_1" : RegionName) ∉ (["candidate_vfma_5"] : List RegionName) from by decide)).trans ((t7.frame "candidate_vfma_1" 0 (show ("candidate_vfma_1" : RegionName) ∉ (["candidate_vsqrt"] : List RegionName) from by decide)).trans ((t6.frame "candidate_vfma_1" 0 (show ("candidate_vfma_1" : RegionName) ∉ (["candidate_vfma_4"] : List RegionName) from by decide)).trans ((t5.frame "candidate_vfma_1" 0 (show ("candidate_vfma_1" : RegionName) ∉ (["candidate_vfma_3"] : List RegionName) from by decide)).trans ((t4.frame "candidate_vfma_1" 0 (show ("candidate_vfma_1" : RegionName) ∉ (["candidate_vfma_2"] : List RegionName) from by decide)).trans h3)))))) h9
  let t11 := (candidate11Plan rest).execute (t10.finish)
  have h11 := candidate11_word rest (t10.finish) h10 ((t10.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vdiv"] : List RegionName) from by decide)).trans ((t9.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vadd"] : List RegionName) from by decide)).trans ((t8.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vfma_5"] : List RegionName) from by decide)).trans ((t7.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vsqrt"] : List RegionName) from by decide)).trans ((t6.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vfma_4"] : List RegionName) from by decide)).trans ((t5.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vfma_3"] : List RegionName) from by decide)).trans ((t4.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vfma_2"] : List RegionName) from by decide)).trans ((t3.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vfma_1"] : List RegionName) from by decide)).trans ((t2.frame "candidate_vfma" 0 (show ("candidate_vfma" : RegionName) ∉ (["candidate_vsub"] : List RegionName) from by decide)).trans h1)))))))))
  have states : Plan.StateSequence [
      candidate0Plan rest,
      candidate1Plan rest,
      candidate2Plan rest,
      candidate3Plan rest,
      candidate4Plan rest,
      candidate5Plan rest,
      candidate6Plan rest,
      candidate7Plan rest,
      candidate8Plan rest,
      candidate9Plan rest,
      candidate10Plan rest,
      candidate11Plan rest] s t11.finish := by
    refine .cons t0.finish rfl ?_
    refine .cons t1.finish rfl ?_
    refine .cons t2.finish rfl ?_
    refine .cons t3.finish rfl ?_
    refine .cons t4.finish rfl ?_
    refine .cons t5.finish rfl ?_
    refine .cons t6.finish rfl ?_
    refine .cons t7.finish rfl ?_
    refine .cons t8.finish rfl ?_
    refine .cons t9.finish rfl ?_
    refine .cons t10.finish rfl ?_
    refine .cons t11.finish rfl ?_
    exact .nil _
  have headState : ((candidateHead rest).execute s).finish = t11.finish :=
    Plan.join_finish_of_states states
  exact (congrArg (fun state : State Word => state.mem "candidate_vfma_6" 0) headState).trans h11

#axiomsClean candidate_head_word

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

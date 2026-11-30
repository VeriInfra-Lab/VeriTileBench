import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.IndexPutCandidate
namespace VeriTile.Triton.FP.FusedRouteBias.Rows17
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000

attribute [local irreducible] indexPutCandidateStart indexPutCandidateStep in
private theorem loop_failure (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32) :
    range (selected rest) "r3_lane" 0 flavor.lanes 1 (indexPutCandidateBody n flavor)
      (indexPutCandidateStart rest n flavor s).val=none := by
  let seed := indexPutCandidateStart rest n flavor s
  have ready := index_put_candidate_start_ready rest n flavor s
  let first := indexPutCandidateStep rest n flavor seed.val 0 ready
  have missing := index_put_candidate_scalar_missing rest n flavor seed.val 0 ready
  have fail := index_put_candidate_next_step_failure rest n flavor first.val 1 missing
  have active : 1<flavor.lanes := by cases flavor <;> decide
  have started : run (selected rest) (indexPutCandidateBody n flavor)
      ((indexPutCandidateStart rest n flavor s).val.setReg "r3_lane" .nat [] (fun _=>0))=some first.val :=
    first.property
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,flavor.lanes_pos,if_true,Nat.zero_add]
  rw [started]
  change range (selected rest) "r3_lane" 1 flavor.lanes 1 (indexPutCandidateBody n flavor) first.val=none
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,active,if_true,fail]
  rfl

attribute [local irreducible] indexPutCandidateStart in
theorem index_put_candidate_failure (rest : Algebra Value32) (n : Nat) (flavor : Flavor) (s : State Value32) :
    run (selected rest) (indexPutCandidate n flavor).surfaceBody s=none := by
  rw [index_put_candidate_parts,run_append,run_append,(indexPutCandidateStart rest n flavor s).property]
  have ended := loop_failure rest n flavor s
  simp [run,step,Option.bind,evalOp_unfold,ended]

end
end VeriTile.Triton.FP.FusedRouteBias.Rows17

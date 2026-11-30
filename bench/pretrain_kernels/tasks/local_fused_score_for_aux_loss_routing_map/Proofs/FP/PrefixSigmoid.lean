import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal1
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseCandidate0
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace SharedWrite Agree)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem alignedSigmoid (rest : Algebra Value32) (rows : Nat) (fit : rows≤32768) (s t : State Value32)
    (read0 : Agree 32768 s t "input0" "input0")
    (j : Fin rows) :
    (runOriginal1 rest rows s).val.mem "vsigmoid" j.val =
      (runCandidate0 rest rows t).val.mem "candidate_vsigmoid" j.val := by
  have aligned0 (off : Nat) (valid : off<32768) : s.mem "input0" off=t.mem "input0" off := read0 ⟨off,valid⟩
  have rowBound := j.isLt
  simp only [runOriginal1,runCandidate0]
  rw [PointwiseScratch.dense_at rows "vsigmoid" _ _ _ j.isLt,
    PointwiseScratch.dense_at rows "candidate_vsigmoid" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  simp (disch := omega) only [aligned0]
  try rfl

attribute [local irreducible] runOriginal1 runCandidate0 in
private theorem launchSigmoidAt (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (rows : Nat) (fit : rows≤32768)
    (lc0 : 32768≤b "input0") (rc0 : 32768≤b "input0")
    (lw : rows≤b "vsigmoid") (rw : rows≤b "candidate_vsigmoid")
    (read0 : Agree 32768 s t "input0" "input0") :
    Nonempty (SharedWrite (selected rest) b (widthOriginal1 rows).surfaceBody (widthCandidate0 rows).surfaceBody
      "vsigmoid" "candidate_vsigmoid" rows s t) := by
  let a := runOriginal1 rest rows s
  let z := runCandidate0 rest rows t
  refine ⟨⟨a.val,z.val,⟨a.property,safeOriginal1 rest rows s b lc0 fit lw⟩,
    ⟨z.property,safeCandidate0 rest rows t b rc0 fit rw⟩,?_,?_,?_⟩⟩
  · intro r i outside
    exact frameOriginal1 rest rows s r i (outside ("vsigmoid",rows) (by simp))
  · intro r i outside
    exact frameCandidate0 rest rows t r i (outside ("candidate_vsigmoid",rows) (by simp))
  · exact alignedSigmoid rest rows fit s t read0

theorem launchSigmoid (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lc0 : 32768≤b "input0") (rc0 : 32768≤b "input0")
    (lw : 32768≤b "vsigmoid") (rw : 32768≤b "candidate_vsigmoid")
    (read0 : Agree 32768 s t "input0" "input0") :
    Nonempty (SharedWrite (selected rest) b original1.surfaceBody candidate0.surfaceBody
      "vsigmoid" "candidate_vsigmoid" 32768 s t) := by
  rw [←widthOriginal1_exact,←widthCandidate0_exact]
  exact launchSigmoidAt rest b s t 32768 (Nat.le_refl _) lc0 rc0 lw rw read0

#axiomsClean launchSigmoid
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

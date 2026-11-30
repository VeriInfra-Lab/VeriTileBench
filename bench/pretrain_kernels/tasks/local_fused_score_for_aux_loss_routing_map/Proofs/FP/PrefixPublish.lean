import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal13
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseCandidate8
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace SharedWrite Agree)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem alignedPublish (rest : Algebra Value32) (rows : Nat) (fit : rows≤32768) (s t : State Value32)
    (read0 : Agree 32768 s t "vto_copy_2" "candidate_vto_copy")
    (j : Fin rows) :
    (runOriginal13 rest rows s).val.mem "out" j.val =
      (runCandidate8 rest rows t).val.mem "out" j.val := by
  have aligned0 (off : Nat) (valid : off<32768) : s.mem "vto_copy_2" off=t.mem "candidate_vto_copy" off := read0 ⟨off,valid⟩
  have rowBound := j.isLt
  simp only [runOriginal13,runCandidate8]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ j.isLt,
    PointwiseScratch.dense_at rows "out" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  simp (disch := omega) only [aligned0]
  try rfl

attribute [local irreducible] runOriginal13 runCandidate8 in
private theorem launchPublishAt (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (rows : Nat) (fit : rows≤32768)
    (lc0 : 32768≤b "vto_copy_2") (rc0 : 32768≤b "candidate_vto_copy")
    (lw : rows≤b "out") (rw : rows≤b "out")
    (read0 : Agree 32768 s t "vto_copy_2" "candidate_vto_copy") :
    Nonempty (SharedWrite (selected rest) b (widthOriginal13 rows).surfaceBody (widthCandidate8 rows).surfaceBody
      "out" "out" rows s t) := by
  let a := runOriginal13 rest rows s
  let z := runCandidate8 rest rows t
  refine ⟨⟨a.val,z.val,⟨a.property,safeOriginal13 rest rows s b lc0 fit lw⟩,
    ⟨z.property,safeCandidate8 rest rows t b rc0 fit rw⟩,?_,?_,?_⟩⟩
  · intro r i outside
    exact frameOriginal13 rest rows s r i (outside ("out",rows) (by simp))
  · intro r i outside
    exact frameCandidate8 rest rows t r i (outside ("out",rows) (by simp))
  · exact alignedPublish rest rows fit s t read0

theorem launchPublish (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lc0 : 32768≤b "vto_copy_2") (rc0 : 32768≤b "candidate_vto_copy")
    (lw : 32768≤b "out") (rw : 32768≤b "out")
    (read0 : Agree 32768 s t "vto_copy_2" "candidate_vto_copy") :
    Nonempty (SharedWrite (selected rest) b original13.surfaceBody candidate8.surfaceBody
      "out" "out" 32768 s t) := by
  rw [←widthOriginal13_exact,←widthCandidate8_exact]
  exact launchPublishAt rest b s t 32768 (Nat.le_refl _) lc0 rc0 lw rw read0

#axiomsClean launchPublish
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

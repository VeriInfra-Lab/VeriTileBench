import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal3
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseCandidate2
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace SharedWrite Agree)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem alignedGuard (rest : Algebra Value32) (rows : Nat) (fit : rows≤256) (s t : State Value32)
    (read0 : Agree 256 s t "vsum_1" "candidate_vsum_1")
    (j : Fin rows) :
    (runOriginal3 rest rows s).val.mem "vadd" j.val =
      (runCandidate2 rest rows t).val.mem "candidate_vadd" j.val := by
  have aligned0 (off : Nat) (valid : off<256) : s.mem "vsum_1" off=t.mem "candidate_vsum_1" off := read0 ⟨off,valid⟩
  have rowBound := j.isLt
  simp only [runOriginal3,runCandidate2]
  rw [PointwiseScratch.dense_at rows "vadd" _ _ _ j.isLt,
    PointwiseScratch.dense_at rows "candidate_vadd" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  simp (disch := omega) only [aligned0]
  try rfl

attribute [local irreducible] runOriginal3 runCandidate2 in
private theorem launchGuardAt (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (rows : Nat) (fit : rows≤256)
    (lc0 : 256≤b "vsum_1") (rc0 : 256≤b "candidate_vsum_1")
    (lw : rows≤b "vadd") (rw : rows≤b "candidate_vadd")
    (read0 : Agree 256 s t "vsum_1" "candidate_vsum_1") :
    Nonempty (SharedWrite (selected rest) b (widthOriginal3 rows).surfaceBody (widthCandidate2 rows).surfaceBody
      "vadd" "candidate_vadd" rows s t) := by
  let a := runOriginal3 rest rows s
  let z := runCandidate2 rest rows t
  refine ⟨⟨a.val,z.val,⟨a.property,safeOriginal3 rest rows s b lc0 fit lw⟩,
    ⟨z.property,safeCandidate2 rest rows t b rc0 fit rw⟩,?_,?_,?_⟩⟩
  · intro r i outside
    exact frameOriginal3 rest rows s r i (outside ("vadd",rows) (by simp))
  · intro r i outside
    exact frameCandidate2 rest rows t r i (outside ("candidate_vadd",rows) (by simp))
  · exact alignedGuard rest rows fit s t read0

theorem launchGuard (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lc0 : 256≤b "vsum_1") (rc0 : 256≤b "candidate_vsum_1")
    (lw : 256≤b "vadd") (rw : 256≤b "candidate_vadd")
    (read0 : Agree 256 s t "vsum_1" "candidate_vsum_1") :
    Nonempty (SharedWrite (selected rest) b original3.surfaceBody candidate2.surfaceBody
      "vadd" "candidate_vadd" 256 s t) := by
  rw [←widthOriginal3_exact,←widthCandidate2_exact]
  exact launchGuardAt rest b s t 256 (Nat.le_refl _) lc0 rc0 lw rw read0

#axiomsClean launchGuard
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal2
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseCandidate1
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace SharedWrite Agree)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem alignedSum (rest : Algebra Value32) (rows : Nat) (fit : rows≤256) (s t : State Value32)
    (read0 : Agree 32768 s t "vsigmoid" "candidate_vsigmoid")
    (j : Fin rows) :
    (runOriginal2 rest rows s).val.mem "vsum_1" j.val =
      (runCandidate1 rest rows t).val.mem "candidate_vsum_1" j.val := by
  have aligned0 (off : Nat) (valid : off<32768) : s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off := read0 ⟨off,valid⟩
  have rowBound := j.isLt
  simp only [runOriginal2,runCandidate1]
  rw [PointwiseScratch.dense_at rows "vsum_1" _ _ _ j.isLt,
    PointwiseScratch.dense_at rows "candidate_vsum_1" _ _ _ j.isLt]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  have loads :
      (fun i : TileIndex [rows,128] => (s.mem "vsigmoid" (i.1.val*128+i.2.1.val)).read .real) =
      (fun i : TileIndex [rows,128] => (t.mem "candidate_vsigmoid" (i.1.val*128+i.2.1.val)).read .real) := by
    funext i
    have limit := i.1.isLt
    have lane := i.2.1.isLt
    exact congrArg (Cell.read .real) (aligned0 _ (by omega))
  rw [loads]
  try rfl

attribute [local irreducible] runOriginal2 runCandidate1 in
private theorem launchSumAt (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (rows : Nat) (fit : rows≤256)
    (lc0 : 32768≤b "vsigmoid") (rc0 : 32768≤b "candidate_vsigmoid")
    (lw : rows≤b "vsum_1") (rw : rows≤b "candidate_vsum_1")
    (read0 : Agree 32768 s t "vsigmoid" "candidate_vsigmoid") :
    Nonempty (SharedWrite (selected rest) b (widthOriginal2 rows).surfaceBody (widthCandidate1 rows).surfaceBody
      "vsum_1" "candidate_vsum_1" rows s t) := by
  let a := runOriginal2 rest rows s
  let z := runCandidate1 rest rows t
  refine ⟨⟨a.val,z.val,⟨a.property,safeOriginal2 rest rows s b lc0 fit lw⟩,
    ⟨z.property,safeCandidate1 rest rows t b rc0 fit rw⟩,?_,?_,?_⟩⟩
  · intro r i outside
    exact frameOriginal2 rest rows s r i (outside ("vsum_1",rows) (by simp))
  · intro r i outside
    exact frameCandidate1 rest rows t r i (outside ("candidate_vsum_1",rows) (by simp))
  · exact alignedSum rest rows fit s t read0

theorem launchSum (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lc0 : 32768≤b "vsigmoid") (rc0 : 32768≤b "candidate_vsigmoid")
    (lw : 256≤b "vsum_1") (rw : 256≤b "candidate_vsum_1")
    (read0 : Agree 32768 s t "vsigmoid" "candidate_vsigmoid") :
    Nonempty (SharedWrite (selected rest) b original2.surfaceBody candidate1.surfaceBody
      "vsum_1" "candidate_vsum_1" 256 s t) := by
  rw [←widthOriginal2_exact,←widthCandidate1_exact]
  exact launchSumAt rest b s t 256 (Nat.le_refl _) lc0 rc0 lw rw read0

#axiomsClean launchSum
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

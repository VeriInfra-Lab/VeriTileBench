import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal12
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseCandidate7
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace SharedWrite Agree)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem alignedMaskToFP (rest : Algebra Value32) (rows : Nat) (fit : rows≤32768) (s t : State Value32)
    (read0 : Agree 32768 s t "vto_copy_1" "candidate_vscatter")
    (j : Fin rows) :
    (runOriginal12 rest rows s).val.mem "vto_copy_2" j.val =
      (runCandidate7 rest rows t).val.mem "candidate_vto_copy" j.val := by
  have aligned0 (off : Nat) (valid : off<32768) : s.mem "vto_copy_1" off=t.mem "candidate_vscatter" off := read0 ⟨off,valid⟩
  have rowBound := j.isLt
  simp only [runOriginal12,runCandidate7]
  rw [PointwiseScratch.dense_at rows "vto_copy_2" _ _ _ j.isLt,
    PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  simp (disch := omega) only [aligned0]
  try rfl

attribute [local irreducible] runOriginal12 runCandidate7 in
private theorem launchMaskToFPAt (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (rows : Nat) (fit : rows≤32768)
    (lc0 : 32768≤b "vto_copy_1") (rc0 : 32768≤b "candidate_vscatter")
    (lw : rows≤b "vto_copy_2") (rw : rows≤b "candidate_vto_copy")
    (read0 : Agree 32768 s t "vto_copy_1" "candidate_vscatter") :
    Nonempty (SharedWrite (selected rest) b (widthOriginal12 rows).surfaceBody (widthCandidate7 rows).surfaceBody
      "vto_copy_2" "candidate_vto_copy" rows s t) := by
  let a := runOriginal12 rest rows s
  let z := runCandidate7 rest rows t
  refine ⟨⟨a.val,z.val,⟨a.property,safeOriginal12 rest rows s b lc0 fit lw⟩,
    ⟨z.property,safeCandidate7 rest rows t b rc0 fit rw⟩,?_,?_,?_⟩⟩
  · intro r i outside
    exact frameOriginal12 rest rows s r i (outside ("vto_copy_2",rows) (by simp))
  · intro r i outside
    exact frameCandidate7 rest rows t r i (outside ("candidate_vto_copy",rows) (by simp))
  · exact alignedMaskToFP rest rows fit s t read0

theorem launchMaskToFP (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lc0 : 32768≤b "vto_copy_1") (rc0 : 32768≤b "candidate_vscatter")
    (lw : 32768≤b "vto_copy_2") (rw : 32768≤b "candidate_vto_copy")
    (read0 : Agree 32768 s t "vto_copy_1" "candidate_vscatter") :
    Nonempty (SharedWrite (selected rest) b original12.surfaceBody candidate7.surfaceBody
      "vto_copy_2" "candidate_vto_copy" 32768 s t) := by
  rw [←widthOriginal12_exact,←widthCandidate7_exact]
  exact launchMaskToFPAt rest b s t 32768 (Nat.le_refl _) lc0 rc0 lw rw read0

#axiomsClean launchMaskToFP
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

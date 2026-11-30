import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal4
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseCandidate3
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace SharedWrite Agree)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem alignedNormalize (rest : Algebra Value32) (rows : Nat) (fit : rows≤32768) (s t : State Value32)
    (read0 : Agree 32768 s t "vsigmoid" "candidate_vsigmoid")
    (read1 : Agree 256 s t "vadd" "candidate_vadd")
    (j : Fin rows) :
    (runOriginal4 rest rows s).val.mem "vdiv" j.val =
      (runCandidate3 rest rows t).val.mem "candidate_vdiv" j.val := by
  have aligned0 (off : Nat) (valid : off<32768) : s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off := read0 ⟨off,valid⟩
  have aligned1 (off : Nat) (valid : off<256) : s.mem "vadd" off=t.mem "candidate_vadd" off := read1 ⟨off,valid⟩
  have rowBound := j.isLt
  simp only [runOriginal4,runCandidate3]
  rw [PointwiseScratch.dense_at rows "vdiv" _ _ _ j.isLt,
    PointwiseScratch.dense_at rows "candidate_vdiv" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  simp (disch := omega) only [aligned0, aligned1]
  try rfl

attribute [local irreducible] runOriginal4 runCandidate3 in
private theorem launchNormalizeAt (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (rows : Nat) (fit : rows≤32768)
    (lc0 : 32768≤b "vsigmoid") (rc0 : 32768≤b "candidate_vsigmoid")
    (lc1 : 256≤b "vadd") (rc1 : 256≤b "candidate_vadd")
    (lw : rows≤b "vdiv") (rw : rows≤b "candidate_vdiv")
    (read0 : Agree 32768 s t "vsigmoid" "candidate_vsigmoid")
    (read1 : Agree 256 s t "vadd" "candidate_vadd") :
    Nonempty (SharedWrite (selected rest) b (widthOriginal4 rows).surfaceBody (widthCandidate3 rows).surfaceBody
      "vdiv" "candidate_vdiv" rows s t) := by
  let a := runOriginal4 rest rows s
  let z := runCandidate3 rest rows t
  refine ⟨⟨a.val,z.val,⟨a.property,safeOriginal4 rest rows s b lc0 lc1 fit lw⟩,
    ⟨z.property,safeCandidate3 rest rows t b rc0 rc1 fit rw⟩,?_,?_,?_⟩⟩
  · intro r i outside
    exact frameOriginal4 rest rows s r i (outside ("vdiv",rows) (by simp))
  · intro r i outside
    exact frameCandidate3 rest rows t r i (outside ("candidate_vdiv",rows) (by simp))
  · exact alignedNormalize rest rows fit s t read0 read1

theorem launchNormalize (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lc0 : 32768≤b "vsigmoid") (rc0 : 32768≤b "candidate_vsigmoid")
    (lc1 : 256≤b "vadd") (rc1 : 256≤b "candidate_vadd")
    (lw : 32768≤b "vdiv") (rw : 32768≤b "candidate_vdiv")
    (read0 : Agree 32768 s t "vsigmoid" "candidate_vsigmoid")
    (read1 : Agree 256 s t "vadd" "candidate_vadd") :
    Nonempty (SharedWrite (selected rest) b original4.surfaceBody candidate3.surfaceBody
      "vdiv" "candidate_vdiv" 32768 s t) := by
  rw [←widthOriginal4_exact,←widthCandidate3_exact]
  exact launchNormalizeAt rest b s t 32768 (Nat.le_refl _) lc0 rc0 lc1 rc1 lw rw read0 read1

#axiomsClean launchNormalize
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

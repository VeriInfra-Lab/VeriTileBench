import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryObservations
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000
open VeriTile.Triton.FP.MLARotary.Prefix (selected)

def candidateSlices := candidate24.surfaceBody ++ candidate25.surfaceBody

def candidateMerge := candidate26.surfaceBody ++ candidate27.surfaceBody

def candidateSuffix := candidateSlices++candidateMerge

attribute [local irreducible] runCandidate24 TileShape.allIndices in
private theorem candidate_zero_slice_at (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b)
    (rows : Nat) (positive : 0<rows) (within : rows≤73728) (s : State Word)
    (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ t, Trace (model (selected oracle)) b (widthCandidate24 rows).surfaceBody s t ∧
      t.mem "input0" 0=Cell.mk .bf16 (store16 minus16) ∧
      t.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16) := by
  let rest := selected oracle
  let t24 := runCandidate24 rest rows s
  have trace24 : Trace (model rest) b (widthCandidate24 rows).surfaceBody s t24.val := by
    exact ⟨t24.property,safeCandidate24 rest rows s b (fits "candidate_vadd_4" 24576 (by decide)) within
      (within.trans (fits "candidate_vslice_backward_2" 73728 (by decide)))⟩
  refine ⟨t24.val,trace24,?_,?_⟩
  · exact (frameCandidate24 rest rows s "input0" 0 (Or.inl (by decide))).trans input
  · exact candidate_padding oracle rows positive s


private theorem candidate_zero_slice (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word)
    (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ t, Trace (model (selected oracle)) b candidate24.surfaceBody s t ∧
      t.mem "input0" 0=Cell.mk .bf16 (store16 minus16) ∧
      t.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16) := by
  rw [←widthCandidate24_exact]
  exact candidate_zero_slice_at oracle b fits 73728 (by decide) (Nat.le_refl _) s input

attribute [local irreducible] runCandidate25 TileShape.allIndices in
private theorem candidate_negative_slice (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word)
    (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16))
    (pad : s.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16)) :
    ∃ t, Trace (model (selected oracle)) b candidate25.surfaceBody s t ∧
      t.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16) ∧
      t.mem "candidate_vslice_backward_3" 0=Cell.mk .bf16 (store16 minus16) := by
  let rest := selected oracle
  let t25 := runCandidate25 rest 73728 s
  have trace25 : Trace (model rest) b candidate25.surfaceBody s t25.val := by
    rw [←widthCandidate25_exact]
    exact ⟨t25.property,safeCandidate25 rest 73728 s b (fits "input0" 196608 (by decide)) (by decide) (fits "candidate_vslice_backward_3" 73728 (by decide))⟩
  refine ⟨t25.val,trace25,?_,?_⟩
  · exact (frameCandidate25 rest 73728 s "candidate_vslice_backward_2" 0 (Or.inl (by decide))).trans pad
  · exact candidate_copy rest 73728 (by decide) s input

private theorem candidate_slices (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word)
    (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ t, Trace (model (selected oracle)) b candidateSlices s t ∧
      t.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16) ∧
      t.mem "candidate_vslice_backward_3" 0=Cell.mk .bf16 (store16 minus16) := by
  obtain ⟨a,first,retained,positive⟩ := candidate_zero_slice oracle b fits s input
  obtain ⟨t,last,pad,negative⟩ := candidate_negative_slice oracle b fits a retained positive
  exact ⟨t,first.concat last,pad,negative⟩

attribute [local irreducible] runCandidate26 runCandidate27 in
private theorem candidate_merge_publish (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word)
    (padding : s.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16))
    (pass : s.mem "candidate_vslice_backward_3" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ t, Trace (model (selected oracle)) b candidateMerge s t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  let rest := selected oracle
  let t26 := runCandidate26 rest 73728 s
  have trace26 : Trace (model rest) b candidate26.surfaceBody s t26.val := by
    rw [←widthCandidate26_exact]
    exact ⟨t26.property,safeCandidate26 rest 73728 s b (fits "candidate_vslice_backward_2" 73728 (by decide)) (fits "candidate_vslice_backward_3" 73728 (by decide)) (by decide) (fits "candidate_vadd_5" 73728 (by decide))⟩
  let t27 := runCandidate27 rest 73728 t26.val
  have trace27 : Trace (model rest) b candidate27.surfaceBody t26.val t27.val := by
    rw [←widthCandidate27_exact]
    exact ⟨t27.property,safeCandidate27 rest 73728 t26.val b (fits "candidate_vadd_5" 73728 (by decide)) (by decide) (fits "out" 73728 (by decide))⟩
  exact ⟨t27.val,trace26.concat trace27,
    candidate_publish rest 73728 (by decide) t26.val (candidate_merge rest 73728 (by decide) s padding pass)⟩

theorem candidate_suffix (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word)
    (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ t, Trace (model (selected oracle)) b candidateSuffix s t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨mid,first,padding,pass⟩ := candidate_slices oracle b fits s input
  obtain ⟨t,last,out⟩ := candidate_merge_publish oracle b fits mid padding pass
  exact ⟨t,first.concat last,out⟩

#axiomsClean candidate_zero_slice
#axiomsClean candidate_negative_slice
#axiomsClean candidate_slices
#axiomsClean candidate_merge_publish
#axiomsClean candidate_suffix
end
end VeriTile.Triton.FP.MLARotary.QueryGradient

import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.MaskOriginal
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.MaskCandidate
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.PrefixMaskToFP
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.PrefixPublish
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window Agree Outside)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

def finishOriginalCode :=
  original9.surfaceBody ++ original10.surfaceBody ++ original11.surfaceBody ++
    original12.surfaceBody ++ original13.surfaceBody

def finishCandidateCode := candidate6.surfaceBody ++ candidate7.surfaceBody ++ candidate8.surfaceBody

def finishOriginalWrites : List Window :=
  [("vto_copy",32768),("vscatter",32768),("vto_copy_1",32768),("vto_copy_2",32768),("out",32768)]

def finishCandidateWrites : List Window :=
  [("candidate_vscatter",32768),("candidate_vto_copy",32768),("out",32768)]

structure Result (rest : Algebra Value32) (b : RegionName→Nat) (s t x y : State Value32) : Prop where
  reference : Trace (selected rest) b finishOriginalCode s x
  candidate : Trace (selected rest) b finishCandidateCode t y
  same : Agree 32768 x y "out" "out"
  originalFrame : Frames finishOriginalWrites s x
  candidateFrame : Frames finishCandidateWrites t y

theorem finish (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lo : ∀ p ∈ finishOriginalWrites, p.2≤b p.1)
    (hi : ∀ p ∈ finishCandidateWrites, p.2≤b p.1)
    (leftSort : 32768≤b "vsort_index") (rightSort : 32768≤b "candidate_vsort_index")
    (indices : Agree 32768 s t "vsort_index" "candidate_vsort_index") :
    ∃ x y, Result rest b s t x y := by
  let raw : SelectedIndex := fun i=>(t.mem "candidate_vsort_index" i.val).read .int
  obtain ⟨a,seedTrace,seedFrame,seed⟩ := setupZero rest b s
    (lo ("vto_copy",32768) (by simp [finishOriginalWrites]))
  have leftIdx (i : Fin 32768) : (a.mem "vsort_index" i.val).read .int=raw i := by
    rw [seedFrame "vsort_index" i.val (by simp [Outside])]
    exact congrArg (Cell.read .int) (indices i)
  obtain ⟨left,ls,lv,lf⟩ := scatterOriginalAt rest 32768 (Nat.le_refl _) b a raw seed leftSort
    (lo ("vto_copy",32768) (by simp [finishOriginalWrites]))
    (lo ("vscatter",32768) (by simp [finishOriginalWrites])) leftIdx
  obtain ⟨right,rs,rv,rf⟩ := scatterCandidateAt rest 32768 (Nat.le_refl _) b t raw rightSort
    (hi ("candidate_vscatter",32768) (by simp [finishCandidateWrites])) (fun _=>rfl)
  have integerBits (i : Fin 32768) : (left.mem "vscatter" i.val).read .int=selectionWord (picked raw i.val 16) := by
    rw [lv i]
    rfl
  obtain ⟨boolean,castTrace,castFrame,castWords⟩ := maskConversion rest b left raw
    (lo ("vscatter",32768) (by simp [finishOriginalWrites]))
    (lo ("vto_copy_1",32768) (by simp [finishOriginalWrites])) integerBits
  have masks : Agree 32768 boolean right "vto_copy_1" "candidate_vscatter" := by
    intro i
    rw [castWords i,rv i]
    rfl
  obtain ⟨mp⟩ := launchMaskToFP rest b boolean right
    (lo ("vto_copy_1",32768) (by simp [finishOriginalWrites]))
    (hi ("candidate_vscatter",32768) (by simp [finishCandidateWrites]))
    (lo ("vto_copy_2",32768) (by simp [finishOriginalWrites]))
    (hi ("candidate_vto_copy",32768) (by simp [finishCandidateWrites])) masks
  obtain ⟨result⟩ := launchPublish rest b mp.left mp.right
    (lo ("vto_copy_2",32768) (by simp [finishOriginalWrites]))
    (hi ("candidate_vto_copy",32768) (by simp [finishCandidateWrites]))
    (lo ("out",32768) (by simp [finishOriginalWrites]))
    (hi ("out",32768) (by simp [finishCandidateWrites])) mp.writeAgreement
  refine ⟨result.left,result.right,?_,?_,result.writeAgreement,?_,?_⟩
  · rw [finishOriginalCode,←maskOriginal_exact]
    exact seedTrace.concat (ls.concat (castTrace.concat (mp.leftTrace.concat result.leftTrace)))
  · rw [finishCandidateCode,←maskCandidate_exact]
    exact rs.concat (mp.rightTrace.concat result.rightTrace)
  · intro r j exterior
    rw [result.leftFrame r j (by intro p h; apply exterior p; simp [finishOriginalWrites] at h ⊢; tauto),
      mp.leftFrame r j (by intro p h; apply exterior p; simp [finishOriginalWrites] at h ⊢; tauto),
      castFrame r j (by intro p h; apply exterior p; simp [finishOriginalWrites] at h ⊢; tauto),
      lf r j (exterior ("vscatter",32768) (by simp [finishOriginalWrites]))]
    exact seedFrame r j (by intro p h; apply exterior p; simp [finishOriginalWrites] at h ⊢; tauto)
  · intro r j exterior
    rw [result.rightFrame r j (by intro p h; apply exterior p; simp [finishCandidateWrites] at h ⊢; tauto),
      mp.rightFrame r j (by intro p h; apply exterior p; simp [finishCandidateWrites] at h ⊢; tauto)]
    exact rf r j (exterior ("candidate_vscatter",32768) (by simp [finishCandidateWrites]))

#axiomsClean finish
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap

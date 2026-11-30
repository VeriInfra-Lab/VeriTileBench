import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Rotation
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 17000000

structure MergePads (rest : Algebra Word) (b : RegionName→Nat) (left right : List ComputeStmt)
    (s t x y : State Word) : Prop where
  referenceTrace : Trace (model rest) b left s x
  candidateTrace : Trace (model rest) b right t y
  outputs : ∀ i : Coordinate, x.mem "vadd_3" (inputLayout i)=y.mem "candidate_vadd_2" (positionLayout i)
  referenceFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vadd_3" ∨ 524288 ≤ i) → x.mem r i=s.mem r i
  transformedFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vadd_1" ∨ 524288 ≤ i) →
    (r ≠ "candidate_vslice_backward" ∨ 524288 ≤ i) → (r ≠ "candidate_vadd_2" ∨ 524288 ≤ i) → y.mem r i=t.mem r i

def mergeNeeds : TailNeeds :=
  [("vadd_2",524288),("vmul_10",524288),("vadd_3",524288),("candidate_vcat_3",524288),
   ("candidate_vmul_8",524288),("candidate_vadd_1",524288),("input0",524288),
   ("candidate_vslice_backward",524288),("candidate_vadd_2",524288)]

theorem merge_at (rest : Algebra Word) (b : RegionName→Nat) (n m : Nat)
    (fitN : n≤524288) (fitM : m≤524288) (coverN : 524288 ≤ n) (coverM : 524288 ≤ m)
    (s t : State Word) (bounded : mergeNeeds.Fits b)
    (rotation : ∀ i : Coordinate, ((s.mem "vadd_2" (inputLayout i)).read .bf16).bf =
      bfAdd zero ((t.mem "candidate_vcat_3" (positionLayout i)).read .bf16).bf)
    (cos : ∀ i : Coordinate, s.mem "vmul_10" (inputLayout i)=t.mem "candidate_vmul_8" (positionLayout i)) :
    ∃ x y, MergePads rest b (widthOriginal20 n).surfaceBody ((widthCandidate17 m).surfaceBody ++
      (widthCandidate18 m).surfaceBody ++ (widthCandidate19 m).surfaceBody) s t x y := by
  obtain ⟨x,xt⟩ := launchOriginal20 rest b n fitN s
    (bounded ("vadd_2",524288) (by simp [mergeNeeds]))
    (bounded ("vmul_10",524288) (by simp [mergeNeeds]))
    (fitN.trans (bounded ("vadd_3",524288) (by simp [mergeNeeds])))
  obtain ⟨u,ut⟩ := launchCandidate17 rest b m fitM t
    (bounded ("candidate_vcat_3",524288) (by simp [mergeNeeds]))
    (bounded ("candidate_vmul_8",524288) (by simp [mergeNeeds]))
    (fitM.trans (bounded ("candidate_vadd_1",524288) (by simp [mergeNeeds])))
  obtain ⟨v,vt⟩ := launchCandidate18 rest b m fitM u
    (bounded ("input0",524288) (by simp [mergeNeeds]))
    (fitM.trans (bounded ("candidate_vslice_backward",524288) (by simp [mergeNeeds])))
  obtain ⟨w,wt⟩ := launchCandidate19 rest b m fitM v
    (bounded ("candidate_vslice_backward",524288) (by simp [mergeNeeds]))
    (bounded ("candidate_vadd_1",524288) (by simp [mergeNeeds]))
    (fitM.trans (bounded ("candidate_vadd_2",524288) (by simp [mergeNeeds])))
  refine ⟨x,w,xt.trace,ut.trace.concat (vt.trace.concat wt.trace),?_,?_,?_⟩
  · intro i
    let a : Fin n := ⟨inputLayout i,(inputLayout_bound i).trans_le coverN⟩
    let c : Fin m := ⟨positionLayout i,(positionLayout_bound i).trans_le coverM⟩
    change x.mem "vadd_3" a.val = w.mem "candidate_vadd_2" c.val
    rw [xt.cells a,wt.cells c,vt.cells c,vt.frame "candidate_vadd_1" c.val (Or.inl (by decide)),ut.cells c]
    change Cell.mk .bf16 (store16 (bfAdd
      ((s.mem "vadd_2" (inputLayout i)).read .bf16).bf
      ((s.mem "vmul_10" (inputLayout i)).read .bf16).bf)) =
      Cell.mk .bf16 (store16 (bfAdd zero (bfAdd
      ((t.mem "candidate_vcat_3" (positionLayout i)).read .bf16).bf
      ((t.mem "candidate_vmul_8" (positionLayout i)).read .bf16).bf)))
    rw [rotation i,cos i,zero_padding_switch]
  · intro r j other
    exact xt.frame r j (other.imp id (fitN.trans ·))
  · intro r j ou ov ow
    rw [wt.frame r j (ow.imp id (fitM.trans ·)),vt.frame r j (ov.imp id (fitM.trans ·)),ut.frame r j (ou.imp id (fitM.trans ·))]

theorem merge (rest : Algebra Word) (b : RegionName→Nat)
    (s t : State Word) (bounded : mergeNeeds.Fits b)
    (rotation : ∀ i : Coordinate, ((s.mem "vadd_2" (inputLayout i)).read .bf16).bf =
      bfAdd zero ((t.mem "candidate_vcat_3" (positionLayout i)).read .bf16).bf)
    (cos : ∀ i : Coordinate, s.mem "vmul_10" (inputLayout i)=t.mem "candidate_vmul_8" (positionLayout i)) :
    ∃ x y, MergePads rest b original20.surfaceBody (candidate17.surfaceBody ++
      candidate18.surfaceBody ++ candidate19.surfaceBody) s t x y := by
  simpa only [widthOriginal20_exact,widthCandidate17_exact,widthCandidate18_exact,widthCandidate19_exact] using
    merge_at rest b 524288 524288 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      s t bounded rotation cos

#axiomsClean merge
end
end VeriTile.Triton.FP.RopeLayout.Gradient

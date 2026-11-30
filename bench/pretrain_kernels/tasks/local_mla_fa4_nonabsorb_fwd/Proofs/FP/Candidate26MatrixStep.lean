import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate26MatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem matrixFrameCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate26 rows cols s) (colsFit : cols≤320) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vmm_2" ∨ 81920≤off) :
    (workCandidate26 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workCandidate26]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_2"
    (fun j=> j.1.val*320+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*320+j.2.1.val
      omega)) _

attribute [local irreducible] prepareCandidate26 workCandidate26 in
theorem executeWordsCandidate26 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (weights : MemoryAs s "candidate_vto_copy_3" 163840 (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0)))))
    (leftFit : 131072≤b "input0") (rightFit : 163840≤b "candidate_vto_copy_3")
    (resultFit : 81920≤b "candidate_vmm_2") :
    ∃ t, Trace (model rest) b candidate26.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_2" ∨ 81920≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) := by
  let a := prepareCandidate26 rest 256 320 s
  let valid := preparedCandidate26 rest 256 320 s
  let t := workCandidate26 rest 256 320 a.val  valid
  have first : Trace (model rest) b (startCandidate26 256 320) s a.val :=
    ⟨a.property,safePrepareCandidate26 rest 256 320 s b⟩
  have middle : Trace (model rest) b (bodyCandidate26 256 320) a.val t.val :=
    ⟨t.property,safeWorkCandidate26 rest 256 320 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate26; rfl
  have newLeft : MemoryAs a.val "input0" 131072 (fun a=>bf (tokens a)) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_3" 163840 (fun a=>bf (initialLatent (decide (a/512<256 ∧ a%512=0)))) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←widthCandidate26_exact,splitCandidate26]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameCandidate26 rest 256 320 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 320) := bf (initialLatent (decide (col.val<256)))
    have readback (i : TileIndex [256,320]) := wordsCandidate26 rest 256 320 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "candidate_vmm_2" t.val (by decide : 0<320) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed

    exact observed

#axiomsClean matrixFrameCandidate26
#axiomsClean executeWordsCandidate26
end
end VeriTile.Triton.FP.NonAbsorbWideScore

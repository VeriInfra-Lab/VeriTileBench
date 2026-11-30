import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate25MatrixWords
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

theorem matrixFrameCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate25 rows cols s) (colsFit : cols≤1536) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vmm_1" ∨ 393216≤off) :
    (workCandidate25 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workCandidate25]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_1"
    (fun j=> j.1.val*1536+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*1536+j.2.1.val
      omega)) _

attribute [local irreducible] prepareCandidate25 workCandidate25 in
theorem executeWordsCandidate25 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_17" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16)))
    (leftFit : 65536≤b "candidate_vto_copy_17") (rightFit : 393216≤b "candidate_vto_copy_2")
    (resultFit : 393216≤b "candidate_vmm_1") :
    ∃ t, Trace (model rest) b candidate25.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vmm_1" ∨ 393216≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  let a := prepareCandidate25 rest 256 1536 s
  let valid := preparedCandidate25 rest 256 1536 s
  let t := workCandidate25 rest 256 1536 a.val  valid
  have first : Trace (model rest) b (startCandidate25 256 1536) s a.val :=
    ⟨a.property,safePrepareCandidate25 rest 256 1536 s b⟩
  have middle : Trace (model rest) b (bodyCandidate25 256 1536) a.val t.val :=
    ⟨t.property,safeWorkCandidate25 rest 256 1536 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate25; rfl
  have newLeft : MemoryAs a.val "candidate_vto_copy_17" 65536 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←widthCandidate25_exact,splitCandidate25]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameCandidate25 rest 256 1536 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1536) := bf (headLane Bool.true (decide (col.val%192=0)))
    have readback (i : TileIndex [256,1536]) := wordsCandidate25 rest 256 1536 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "candidate_vmm_1" t.val (by decide : 0<1536) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%1536%192=off%192 by omega] at observed
    exact observed

#axiomsClean matrixFrameCandidate25
#axiomsClean executeWordsCandidate25
end
end VeriTile.Triton.FP.NonAbsorbWideScore

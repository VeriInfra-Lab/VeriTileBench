import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate4

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultCandidate4At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareCandidate4 rest rows cols s
  workCandidate4 rest rows cols a.val (preparedCandidate4 rest rows cols s) |>.val

theorem matrix_runCandidate4At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthCandidate4 rows cols).surfaceBody s=some (resultCandidate4At rest rows cols s) := by
  rw [splitCandidate4,run_append,(prepareCandidate4 rest rows cols s).property]
  exact (workCandidate4 rest rows cols (prepareCandidate4 rest rows cols s).val
    (preparedCandidate4 rest rows cols s)).property

theorem frameCandidate4At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤96) (fitCols : cols≤1024) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmm_4" ∨ 98304 ≤ i) →
      (resultCandidate4At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "candidate_vmm_4" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*1024+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultCandidate4At,workCandidate4]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_4"
    (fun u => u.1.val*1024+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareCandidate4 workCandidate4 in
theorem matrix_safeCandidate4At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤1024) (a : 20480≤b "input0")
    (w : 65536≤b "candidate_vmul") (o : 98304≤b "candidate_vmm_4") :
    WriteStep (model rest) b (widthCandidate4 rows cols).surfaceBody "candidate_vmm_4" 98304 s
      (resultCandidate4At rest rows cols s) := by
  let seed := prepareCandidate4 rest rows cols s
  have ready := preparedCandidate4 rest rows cols s
  let last := workCandidate4 rest rows cols seed.val ready
  have init : Trace (model rest) b (startCandidate4 rows cols) s seed.val :=
    ⟨seed.property,safePrepareCandidate4 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyCandidate4 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkCandidate4 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthCandidate4 rows cols).surfaceBody s := by
    rw [splitCandidate4]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runCandidate4At rest rows cols s,safe⟩,frameCandidate4At rest rows cols s rowsFit colsFit⟩

theorem matrixStepCandidate4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b candidate4.surfaceBody "candidate_vmm_4" 98304 s
      (resultCandidate4At rest 96 1024 s) := by
  rw [←widthCandidate4_exact]
  exact matrix_safeCandidate4At rest 96 1024 s b (by decide) (by decide)
    (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_4" 98304 (by decide))

#axiomsClean matrixStepCandidate4
end
end VeriTile.Triton.FP.ChunkedLM.DX

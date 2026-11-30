import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate82

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultCandidate82At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareCandidate82 rest rows cols s
  workCandidate82 rest rows cols a.val (preparedCandidate82 rest rows cols s) |>.val

theorem matrix_runCandidate82At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthCandidate82 rows cols).surfaceBody s=some (resultCandidate82At rest rows cols s) := by
  rw [splitCandidate82,run_append,(prepareCandidate82 rest rows cols s).property]
  exact (workCandidate82 rest rows cols (prepareCandidate82 rest rows cols s).val
    (preparedCandidate82 rest rows cols s)).property

theorem frameCandidate82At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤96) (fitCols : cols≤1024) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmm_10" ∨ 98304 ≤ i) →
      (resultCandidate82At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "candidate_vmm_10" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*1024+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultCandidate82At,workCandidate82]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_10"
    (fun u => u.1.val*1024+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareCandidate82 workCandidate82 in
theorem matrix_safeCandidate82At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤1024) (a : 20480≤b "input0")
    (w : 65536≤b "candidate_vmul") (o : 98304≤b "candidate_vmm_10") :
    WriteStep (model rest) b (widthCandidate82 rows cols).surfaceBody "candidate_vmm_10" 98304 s
      (resultCandidate82At rest rows cols s) := by
  let seed := prepareCandidate82 rest rows cols s
  have ready := preparedCandidate82 rest rows cols s
  let last := workCandidate82 rest rows cols seed.val ready
  have init : Trace (model rest) b (startCandidate82 rows cols) s seed.val :=
    ⟨seed.property,safePrepareCandidate82 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyCandidate82 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkCandidate82 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthCandidate82 rows cols).surfaceBody s := by
    rw [splitCandidate82]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runCandidate82At rest rows cols s,safe⟩,frameCandidate82At rest rows cols s rowsFit colsFit⟩

theorem matrixStepCandidate82 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b candidate82.surfaceBody "candidate_vmm_10" 98304 s
      (resultCandidate82At rest 96 1024 s) := by
  rw [←widthCandidate82_exact]
  exact matrix_safeCandidate82At rest 96 1024 s b (by decide) (by decide)
    (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_10" 98304 (by decide))

#axiomsClean matrixStepCandidate82
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate119

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultCandidate119At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareCandidate119 rest rows cols s
  workCandidate119 rest rows cols a.val (preparedCandidate119 rest rows cols s) |>.val

theorem matrix_runCandidate119At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthCandidate119 rows cols).surfaceBody s=some (resultCandidate119At rest rows cols s) := by
  rw [splitCandidate119,run_append,(prepareCandidate119 rest rows cols s).property]
  exact (workCandidate119 rest rows cols (prepareCandidate119 rest rows cols s).val
    (preparedCandidate119 rest rows cols s)).property

theorem frameCandidate119At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤96) (fitCols : cols≤64) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmm_11" ∨ 6144 ≤ i) →
      (resultCandidate119At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "candidate_vmm_11" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*64+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultCandidate119At,workCandidate119]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_11"
    (fun u => u.1.val*64+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareCandidate119 workCandidate119 in
theorem matrix_safeCandidate119At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤64) (a : 98304≤b "candidate_vto_copy_15")
    (w : 65536≤b "candidate_vmul") (o : 6144≤b "candidate_vmm_11") :
    WriteStep (model rest) b (widthCandidate119 rows cols).surfaceBody "candidate_vmm_11" 6144 s
      (resultCandidate119At rest rows cols s) := by
  let seed := prepareCandidate119 rest rows cols s
  have ready := preparedCandidate119 rest rows cols s
  let last := workCandidate119 rest rows cols seed.val ready
  have init : Trace (model rest) b (startCandidate119 rows cols) s seed.val :=
    ⟨seed.property,safePrepareCandidate119 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyCandidate119 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkCandidate119 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthCandidate119 rows cols).surfaceBody s := by
    rw [splitCandidate119]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runCandidate119At rest rows cols s,safe⟩,frameCandidate119At rest rows cols s rowsFit colsFit⟩

theorem matrixStepCandidate119 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b candidate119.surfaceBody "candidate_vmm_11" 6144 s
      (resultCandidate119At rest 96 64 s) := by
  rw [←widthCandidate119_exact]
  exact matrix_safeCandidate119At rest 96 64 s b (by decide) (by decide)
    (fit "candidate_vto_copy_15" 98304 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_11" 6144 (by decide))

#axiomsClean matrixStepCandidate119
end
end VeriTile.Triton.FP.ChunkedLM.DX

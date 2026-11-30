import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate41

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultCandidate41At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareCandidate41 rest rows cols s
  workCandidate41 rest rows cols a.val (preparedCandidate41 rest rows cols s) |>.val

theorem matrix_runCandidate41At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthCandidate41 rows cols).surfaceBody s=some (resultCandidate41At rest rows cols s) := by
  rw [splitCandidate41,run_append,(prepareCandidate41 rest rows cols s).property]
  exact (workCandidate41 rest rows cols (prepareCandidate41 rest rows cols s).val
    (preparedCandidate41 rest rows cols s)).property

theorem frameCandidate41At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤96) (fitCols : cols≤64) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmm_5" ∨ 6144 ≤ i) →
      (resultCandidate41At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "candidate_vmm_5" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*64+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultCandidate41At,workCandidate41]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_5"
    (fun u => u.1.val*64+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareCandidate41 workCandidate41 in
theorem matrix_safeCandidate41At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤64) (a : 98304≤b "candidate_vto_copy_7")
    (w : 65536≤b "candidate_vmul") (o : 6144≤b "candidate_vmm_5") :
    WriteStep (model rest) b (widthCandidate41 rows cols).surfaceBody "candidate_vmm_5" 6144 s
      (resultCandidate41At rest rows cols s) := by
  let seed := prepareCandidate41 rest rows cols s
  have ready := preparedCandidate41 rest rows cols s
  let last := workCandidate41 rest rows cols seed.val ready
  have init : Trace (model rest) b (startCandidate41 rows cols) s seed.val :=
    ⟨seed.property,safePrepareCandidate41 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyCandidate41 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkCandidate41 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthCandidate41 rows cols).surfaceBody s := by
    rw [splitCandidate41]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runCandidate41At rest rows cols s,safe⟩,frameCandidate41At rest rows cols s rowsFit colsFit⟩

theorem matrixStepCandidate41 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b candidate41.surfaceBody "candidate_vmm_5" 6144 s
      (resultCandidate41At rest 96 64 s) := by
  rw [←widthCandidate41_exact]
  exact matrix_safeCandidate41At rest 96 64 s b (by decide) (by decide)
    (fit "candidate_vto_copy_7" 98304 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_5" 6144 (by decide))

#axiomsClean matrixStepCandidate41
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate158

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultCandidate158At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareCandidate158 rest rows cols s
  workCandidate158 rest rows cols a.val (preparedCandidate158 rest rows cols s) |>.val

theorem matrix_runCandidate158At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthCandidate158 rows cols).surfaceBody s=some (resultCandidate158At rest rows cols s) := by
  rw [splitCandidate158,run_append,(prepareCandidate158 rest rows cols s).property]
  exact (workCandidate158 rest rows cols (prepareCandidate158 rest rows cols s).val
    (preparedCandidate158 rest rows cols s)).property

theorem frameCandidate158At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤32) (fitCols : cols≤64) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmm_14" ∨ 2048 ≤ i) →
      (resultCandidate158At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "candidate_vmm_14" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*64+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultCandidate158At,workCandidate158]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_14"
    (fun u => u.1.val*64+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareCandidate158 workCandidate158 in
theorem matrix_safeCandidate158At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤32) (colsFit : cols≤64) (a : 32768≤b "candidate_vto_copy_19")
    (w : 65536≤b "candidate_vmul") (o : 2048≤b "candidate_vmm_14") :
    WriteStep (model rest) b (widthCandidate158 rows cols).surfaceBody "candidate_vmm_14" 2048 s
      (resultCandidate158At rest rows cols s) := by
  let seed := prepareCandidate158 rest rows cols s
  have ready := preparedCandidate158 rest rows cols s
  let last := workCandidate158 rest rows cols seed.val ready
  have init : Trace (model rest) b (startCandidate158 rows cols) s seed.val :=
    ⟨seed.property,safePrepareCandidate158 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyCandidate158 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkCandidate158 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthCandidate158 rows cols).surfaceBody s := by
    rw [splitCandidate158]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runCandidate158At rest rows cols s,safe⟩,frameCandidate158At rest rows cols s rowsFit colsFit⟩

theorem matrixStepCandidate158 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b candidate158.surfaceBody "candidate_vmm_14" 2048 s
      (resultCandidate158At rest 32 64 s) := by
  rw [←widthCandidate158_exact]
  exact matrix_safeCandidate158At rest 32 64 s b (by decide) (by decide)
    (fit "candidate_vto_copy_19" 32768 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_14" 2048 (by decide))

#axiomsClean matrixStepCandidate158
end
end VeriTile.Triton.FP.ChunkedLM.DX

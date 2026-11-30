import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate121

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def resultCandidate121At (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let a := prepareCandidate121 rest rows cols s
  workCandidate121 rest rows cols a.val (preparedCandidate121 rest rows cols s) |>.val

theorem matrix_runCandidate121At (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    run (model rest) (widthCandidate121 rows cols).surfaceBody s=some (resultCandidate121At rest rows cols s) := by
  rw [splitCandidate121,run_append,(prepareCandidate121 rest rows cols s).property]
  exact (workCandidate121 rest rows cols (prepareCandidate121 rest rows cols s).val
    (preparedCandidate121 rest rows cols s)).property

theorem frameCandidate121At (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (fitRows : rows≤32) (fitCols : cols≤1024) :
    ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmm_13" ∨ 32768 ≤ i) →
      (resultCandidate121At rest rows cols s).mem r i = s.mem r i := by
  intro r i avoid
  have missed : r ≠ "candidate_vmm_13" ∨ ∀ u : TileIndex [rows,cols],
      u ∈ TileShape.allIndices [rows,cols] → i ≠ u.1.val*1024+u.2.1.val := by
    rcases avoid with other | beyond
    · exact Or.inl other
    · exact Or.inr (fun u _ => by
        have hr := u.1.isLt
        have hc := u.2.1.isLt
        omega)
  simp only [resultCandidate121At,workCandidate121]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_13"
    (fun u => u.1.val*1024+u.2.1.val) _ _ r i missed _

attribute [local irreducible] prepareCandidate121 workCandidate121 in
theorem matrix_safeCandidate121At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤32) (colsFit : cols≤1024) (a : 20480≤b "input0")
    (w : 65536≤b "candidate_vmul") (o : 32768≤b "candidate_vmm_13") :
    WriteStep (model rest) b (widthCandidate121 rows cols).surfaceBody "candidate_vmm_13" 32768 s
      (resultCandidate121At rest rows cols s) := by
  let seed := prepareCandidate121 rest rows cols s
  have ready := preparedCandidate121 rest rows cols s
  let last := workCandidate121 rest rows cols seed.val ready
  have init : Trace (model rest) b (startCandidate121 rows cols) s seed.val :=
    ⟨seed.property,safePrepareCandidate121 rest rows cols s b⟩
  have used : Trace (model rest) b (bodyCandidate121 rows cols) seed.val last.val :=
    ⟨last.property,safeWorkCandidate121 rest rows cols seed.val ready b rowsFit colsFit a w o⟩
  have safe : Safety.traceSafeList (model rest) b (widthCandidate121 rows cols).surfaceBody s := by
    rw [splitCandidate121]
    exact (init.concat used).safe
  exact ⟨⟨matrix_runCandidate121At rest rows cols s,safe⟩,frameCandidate121At rest rows cols s rowsFit colsFit⟩

theorem matrixStepCandidate121 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    WriteStep (model rest) b candidate121.surfaceBody "candidate_vmm_13" 32768 s
      (resultCandidate121At rest 32 1024 s) := by
  rw [←widthCandidate121_exact]
  exact matrix_safeCandidate121At rest 32 1024 s b (by decide) (by decide)
    (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_13" 32768 (by decide))

#axiomsClean matrixStepCandidate121
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.MatrixCandidate33
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.MatrixWord

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem matrix_zero_candidate33 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate33 rows cols s) (fit : cols≤1024)
    (inputs : Entire s "input0" (bf plus16)) (weights : Entire s "candidate_vmul" (bf plus16))
    (i : TileIndex [rows,cols]) :
    (workCandidate33 rest rows cols s axes).val.mem "candidate_vmm_2" (matrixOffset i)=bf plus16 := by
  simp only [workCandidate33]
  refine (State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_2" (fun j=>j.1.val*1024+j.2.1.val)
    _ _ i (matrix_injective fit)).trans ?_
  unfold Entire at inputs weights
  simp only [inputs,weights,read_bf]
  exact matrixWord rest i

theorem matrix_frame_candidate33 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate33 rows cols s) : MatrixFrame "candidate_vmm_2" s (workCandidate33 rest rows cols s axes).val := by
  intro r i other
  simp only [workCandidate33]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_2"
    (fun j=>j.1.val*1024+j.2.1.val) _ _ r i (Or.inl other) _

attribute [local irreducible] prepareCandidate33 workCandidate33 in
theorem execute_candidate33_matrix_at (rest : Algebra Word) (b : RegionName→Nat) (rows cols : Nat)
    (s : State Word) (rowsFit : rows≤96) (colsFit : cols≤1024)
    (inputs : Entire s "input0" (bf plus16)) (weights : Entire s "candidate_vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "candidate_vmul")
    (oFit : 98304≤b "candidate_vmm_2") :
    ∃ t, Trace (model rest) b (widthCandidate33 rows cols).surfaceBody s t ∧
      MatrixFrame "candidate_vmm_2" s t ∧ (∀ i : TileIndex [rows,cols], t.mem "candidate_vmm_2" (matrixOffset i)=bf plus16) := by
  let a := prepareCandidate33 rest rows cols s
  let valid := preparedCandidate33 rest rows cols s
  let t := workCandidate33 rest rows cols a.val valid
  have i : Trace (model rest) b (startCandidate33 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate33 rest rows cols s b⟩
  have w : Trace (model rest) b (bodyCandidate33 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate33 rest rows cols a.val valid b rowsFit colsFit aFit wFit oFit⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate33; rfl
  have lhs : Entire a.val "input0" (bf plus16) := by intro j; rw [mem]; exact inputs j
  have rhs : Entire a.val "candidate_vmul" (bf plus16) := by intro j; rw [mem]; exact weights j
  refine ⟨t.val,?_,?_,matrix_zero_candidate33 rest rows cols a.val valid colsFit lhs rhs⟩
  · rw [splitCandidate33]
    exact i.concat w
  · intro r off different
    exact (matrix_frame_candidate33 rest rows cols a.val valid r off different).trans (congrFun (congrFun mem r) off)

theorem execute_candidate33_matrix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : Entire s "input0" (bf plus16)) (weights : Entire s "candidate_vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "candidate_vmul")
    (oFit : 98304≤b "candidate_vmm_2") :
    ∃ t, Trace (model rest) b candidate33.surfaceBody s t ∧
      MatrixFrame "candidate_vmm_2" s t ∧ Filled t "candidate_vmm_2" 98304 (bf plus16) := by
  obtain ⟨t,ran,frame,seen⟩ := execute_candidate33_matrix_at rest b 96 1024 s (by decide) (by decide)
    inputs weights aFit wFit oFit
  exact ⟨t,widthCandidate33_exact ▸ ran,frame,flatten t _ _ seen⟩

#axiomsClean matrix_zero_candidate33
#axiomsClean matrix_frame_candidate33
#axiomsClean execute_candidate33_matrix_at
#axiomsClean execute_candidate33_matrix
end
end VeriTile.Triton.FP.ChunkedLM

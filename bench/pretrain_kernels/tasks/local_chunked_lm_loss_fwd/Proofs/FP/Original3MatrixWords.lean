import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.MatrixOriginal3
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

theorem matrix_zero_original3 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal3 rows cols s) (fit : cols≤1024)
    (inputs : Entire s "input0" (bf plus16)) (weights : Entire s "vmul" (bf plus16))
    (i : TileIndex [rows,cols]) :
    (workOriginal3 rest rows cols s axes).val.mem "vmm" (matrixOffset i)=bf plus16 := by
  simp only [workOriginal3]
  refine (State.scatter_readback (shape:=[rows,cols]) "vmm" (fun j=>j.1.val*1024+j.2.1.val)
    _ _ i (matrix_injective fit)).trans ?_
  unfold Entire at inputs weights
  simp only [inputs,weights,read_bf]
  exact matrixWord rest i

theorem matrix_frame_original3 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal3 rows cols s) : MatrixFrame "vmm" s (workOriginal3 rest rows cols s axes).val := by
  intro r i other
  simp only [workOriginal3]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm"
    (fun j=>j.1.val*1024+j.2.1.val) _ _ r i (Or.inl other) _

attribute [local irreducible] prepareOriginal3 workOriginal3 in
theorem execute_original3_matrix_at (rest : Algebra Word) (b : RegionName→Nat) (rows cols : Nat)
    (s : State Word) (rowsFit : rows≤320) (colsFit : cols≤1024)
    (inputs : Entire s "input0" (bf plus16)) (weights : Entire s "vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "vmul")
    (oFit : 327680≤b "vmm") :
    ∃ t, Trace (model rest) b (widthOriginal3 rows cols).surfaceBody s t ∧
      MatrixFrame "vmm" s t ∧ (∀ i : TileIndex [rows,cols], t.mem "vmm" (matrixOffset i)=bf plus16) := by
  let a := prepareOriginal3 rest rows cols s
  let valid := preparedOriginal3 rest rows cols s
  let t := workOriginal3 rest rows cols a.val valid
  have i : Trace (model rest) b (startOriginal3 rows cols) s a.val :=
    ⟨a.property,safePrepareOriginal3 rest rows cols s b⟩
  have w : Trace (model rest) b (bodyOriginal3 rows cols) a.val t.val :=
    ⟨t.property,safeWorkOriginal3 rest rows cols a.val valid b rowsFit colsFit aFit wFit oFit⟩
  have mem : a.val.mem=s.mem := by unfold a prepareOriginal3; rfl
  have lhs : Entire a.val "input0" (bf plus16) := by intro j; rw [mem]; exact inputs j
  have rhs : Entire a.val "vmul" (bf plus16) := by intro j; rw [mem]; exact weights j
  refine ⟨t.val,?_,?_,matrix_zero_original3 rest rows cols a.val valid colsFit lhs rhs⟩
  · rw [splitOriginal3]
    exact i.concat w
  · intro r off different
    exact (matrix_frame_original3 rest rows cols a.val valid r off different).trans (congrFun (congrFun mem r) off)

theorem execute_original3_matrix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : Entire s "input0" (bf plus16)) (weights : Entire s "vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "vmul")
    (oFit : 327680≤b "vmm") :
    ∃ t, Trace (model rest) b original3.surfaceBody s t ∧
      MatrixFrame "vmm" s t ∧ Filled t "vmm" 327680 (bf plus16) := by
  obtain ⟨t,ran,frame,seen⟩ := execute_original3_matrix_at rest b 320 1024 s (by decide) (by decide)
    inputs weights aFit wFit oFit
  exact ⟨t,widthOriginal3_exact ▸ ran,frame,flatten t _ _ seen⟩

#axiomsClean matrix_zero_original3
#axiomsClean matrix_frame_original3
#axiomsClean execute_original3_matrix_at
#axiomsClean execute_original3_matrix
end
end VeriTile.Triton.FP.ChunkedLM

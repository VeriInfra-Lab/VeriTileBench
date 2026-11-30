import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixCandidate45

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
open VeriTile.Triton.FP.ChunkedLM (model bf f32 Entire Filled read_bf read_f32 matrixOffset matrix_injective flatten)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem wordCandidate45 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate45 rows cols s) (fit : cols≤1024)
    (inputs : ∀ i, s.mem "input0" i = bf (inputWord i)) (weights : Entire s "candidate_vmul" (bf plus16))
    (i : TileIndex [rows,cols]) :
    (workCandidate45 rest rows cols s axes).val.mem "candidate_vmm_7" (matrixOffset i)=bf plus16 := by
  simp only [workCandidate45]
  refine (State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_7" (fun j=>j.1.val*1024+j.2.1.val)
    _ _ i (matrix_injective fit)).trans ?_
  unfold Entire at weights
  simp only [inputs,weights,read_bf]
  apply zeroLogit

theorem frameCandidate45Matrix (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate45 rows cols s) : MatrixFrame "candidate_vmm_7" s (workCandidate45 rest rows cols s axes).val := by
  intro r i other
  simp only [workCandidate45]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_7"
    (fun j=>j.1.val*1024+j.2.1.val) _ _ r i (Or.inl other) _

attribute [local irreducible] prepareCandidate45 workCandidate45 in
theorem observeCandidate45MatrixAt (rest : Algebra Word) (b : RegionName→Nat) (rows cols : Nat) (s : State Word)
    (rowsFit : rows≤96) (colsFit : cols≤1024)

    (inputs : ∀ i, s.mem "input0" i = bf (inputWord i)) (weights : Entire s "candidate_vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "candidate_vmul")
    (oFit : 98304≤b "candidate_vmm_7") :
    ∃ t, Trace (model rest) b (widthCandidate45 rows cols).surfaceBody s t ∧
      MatrixFrame "candidate_vmm_7" s t ∧ (∀ i : TileIndex [rows,cols], t.mem "candidate_vmm_7" (matrixOffset i)=(bf plus16)) := by
  let a := prepareCandidate45 rest rows cols s
  let valid := preparedCandidate45 rest rows cols s
  let t := workCandidate45 rest rows cols a.val valid
  have i : Trace (model rest) b (startCandidate45 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate45 rest rows cols s b⟩
  have w : Trace (model rest) b (bodyCandidate45 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate45 rest rows cols a.val valid b rowsFit colsFit aFit wFit oFit⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate45; rfl
  have lhs : ∀ i, a.val.mem "input0" i = bf (inputWord i) := by intro i; rw [mem]; exact inputs i
  have rhs : Entire a.val "candidate_vmul" (bf plus16) := by intro i; rw [mem]; exact weights i
  refine ⟨t.val,?_,?_,fun i => wordCandidate45 rest rows cols a.val valid colsFit lhs rhs i⟩
  · rw [splitCandidate45]
    exact i.concat w
  · intro r off different
    exact (frameCandidate45Matrix rest rows cols a.val valid r off different).trans (congrFun (congrFun mem r) off)

theorem observeCandidate45Matrix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : ∀ i, s.mem "input0" i = bf (inputWord i)) (weights : Entire s "candidate_vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "candidate_vmul")
    (oFit : 98304≤b "candidate_vmm_7") :
    ∃ t, Trace (model rest) b candidate45.surfaceBody s t ∧
      MatrixFrame "candidate_vmm_7" s t ∧ (Filled t "candidate_vmm_7" 98304 (bf plus16)) := by
  obtain ⟨t,ran,frame,seen⟩ := observeCandidate45MatrixAt rest b 96 1024 s (by decide) (by decide)
    inputs weights aFit wFit oFit
  exact ⟨t,widthCandidate45_exact ▸ ran,frame,flatten t _ _ seen⟩

#axiomsClean observeCandidate45Matrix
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

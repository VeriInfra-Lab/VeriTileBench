import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixCandidate127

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

theorem wordCandidate127 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate127 rows cols s) (fit : cols≤1024)
    (inputs : ∀ i, s.mem "input0" i = bf (inputWord i)) (weights : Entire s "candidate_vmul" (bf plus16))
    (i : TileIndex [rows,cols]) :
    (workCandidate127 rest rows cols s axes).val.mem "candidate_vmm_13" (matrixOffset i)=bf plus16 := by
  simp only [workCandidate127]
  refine (State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_13" (fun j=>j.1.val*1024+j.2.1.val)
    _ _ i (matrix_injective fit)).trans ?_
  unfold Entire at weights
  simp only [inputs,weights,read_bf]
  apply zeroLogit

theorem frameCandidate127Matrix (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate127 rows cols s) : MatrixFrame "candidate_vmm_13" s (workCandidate127 rest rows cols s axes).val := by
  intro r i other
  simp only [workCandidate127]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_13"
    (fun j=>j.1.val*1024+j.2.1.val) _ _ r i (Or.inl other) _

attribute [local irreducible] prepareCandidate127 workCandidate127 in
theorem observeCandidate127MatrixAt (rest : Algebra Word) (b : RegionName→Nat) (rows cols : Nat) (s : State Word)
    (rowsFit : rows≤32) (colsFit : cols≤1024)

    (inputs : ∀ i, s.mem "input0" i = bf (inputWord i)) (weights : Entire s "candidate_vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "candidate_vmul")
    (oFit : 32768≤b "candidate_vmm_13") :
    ∃ t, Trace (model rest) b (widthCandidate127 rows cols).surfaceBody s t ∧
      MatrixFrame "candidate_vmm_13" s t ∧ (∀ i : TileIndex [rows,cols], t.mem "candidate_vmm_13" (matrixOffset i)=(bf plus16)) := by
  let a := prepareCandidate127 rest rows cols s
  let valid := preparedCandidate127 rest rows cols s
  let t := workCandidate127 rest rows cols a.val valid
  have i : Trace (model rest) b (startCandidate127 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate127 rest rows cols s b⟩
  have w : Trace (model rest) b (bodyCandidate127 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate127 rest rows cols a.val valid b rowsFit colsFit aFit wFit oFit⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate127; rfl
  have lhs : ∀ i, a.val.mem "input0" i = bf (inputWord i) := by intro i; rw [mem]; exact inputs i
  have rhs : Entire a.val "candidate_vmul" (bf plus16) := by intro i; rw [mem]; exact weights i
  refine ⟨t.val,?_,?_,fun i => wordCandidate127 rest rows cols a.val valid colsFit lhs rhs i⟩
  · rw [splitCandidate127]
    exact i.concat w
  · intro r off different
    exact (frameCandidate127Matrix rest rows cols a.val valid r off different).trans (congrFun (congrFun mem r) off)

theorem observeCandidate127Matrix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : ∀ i, s.mem "input0" i = bf (inputWord i)) (weights : Entire s "candidate_vmul" (bf plus16))
    (aFit : 20480≤b "input0") (wFit : 65536≤b "candidate_vmul")
    (oFit : 32768≤b "candidate_vmm_13") :
    ∃ t, Trace (model rest) b candidate127.surfaceBody s t ∧
      MatrixFrame "candidate_vmm_13" s t ∧ (Filled t "candidate_vmm_13" 32768 (bf plus16)) := by
  obtain ⟨t,ran,frame,seen⟩ := observeCandidate127MatrixAt rest b 32 1024 s (by decide) (by decide)
    inputs weights aFit wFit oFit
  exact ⟨t,widthCandidate127_exact ▸ ran,frame,flatten t _ _ seen⟩

#axiomsClean observeCandidate127Matrix
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

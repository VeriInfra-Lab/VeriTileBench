import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixCandidate166

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Triton.FP.ChunkedLM (model bf f32 Entire Filled read_bf read_f32 matrixOffset matrix_injective flatten)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 2500000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem wordCandidate166 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate166 rows cols s) (fit : cols≤64)
    (weights : ∀ i, i < 32 → s.mem "candidate_vto_copy_20" (i*1024+1) = f32 (FP.cast .fp32 .ieeeValue unit16))
    (inputs : ∀ i, i < 32 → s.mem "candidate_vto_copy_21" (i*64) = f32 (FP.cast .fp32 .ieeeValue (rowInput (288+i))))
    (row : Fin rows) (col : Fin cols) (rowIndex : row.val=1) (colIndex : col.val=0) :
    (workCandidate166 rest rows cols s axes).val.mem "candidate_vmm_15" (row.val*64+col.val)=f32 (dotRange 288 32 zero32) := by
  simp only [workCandidate166]
  refine (State.scatter_readback (shape:=[rows,cols]) "candidate_vmm_15" (fun j=>j.1.val*64+j.2.1.val)
    _ _ (row,col,PUnit.unit) (weight_injective fit)).trans ?_
  let lhs : Values Word .real [rows,32] :=
    fun i => (s.mem "candidate_vto_copy_20" (i.2.1.val%32*1024+i.1.val%1024)).read .real
  let rhs : Values Word .real [32,cols] :=
    fun i => (s.mem "candidate_vto_copy_21" (i.1.val%32*64+i.2.1.val%64)).read .real
  change Cell.mk .real ((model rest).cast none .fp32 .real
    (values (scalar (FA4MLA.arithmetic (elementary rest))) .fp32 .fp32 [] lhs rhs
      (row,col,PUnit.unit))) = _
  apply wordGradient32 rest lhs rhs row col 288
  · intro i
    have bound := i.isLt
    dsimp only [lhs,rhs]
    simp only [rowIndex, Nat.one_mod, Nat.mod_eq_of_lt bound]
    rw [weights _ bound,read_f32]
  · intro i
    have bound := i.isLt
    dsimp only [lhs,rhs]
    simp only [colIndex, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt bound]
    rw [inputs _ bound,read_f32]

theorem frameCandidate166Matrix (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate166 rows cols s) : MatrixFrame "candidate_vmm_15" s (workCandidate166 rest rows cols s axes).val := by
  intro r i other
  simp only [workCandidate166]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_15"
    (fun j=>j.1.val*64+j.2.1.val) _ _ r i (Or.inl other) _

attribute [local irreducible] prepareCandidate166 workCandidate166 in
theorem observeCandidate166MatrixAt (rest : Algebra Word) (b : RegionName→Nat) (rows cols : Nat) (s : State Word)
    (rowsFit : rows≤1024) (colsFit : cols≤64)
    (row : Fin rows) (col : Fin cols) (rowIndex : row.val=1) (colIndex : col.val=0)
    (weights : ∀ i, i < 32 → s.mem "candidate_vto_copy_20" (i*1024+1) = f32 (FP.cast .fp32 .ieeeValue unit16))
    (inputs : ∀ i, i < 32 → s.mem "candidate_vto_copy_21" (i*64) = f32 (FP.cast .fp32 .ieeeValue (rowInput (288+i))))
    (aFit : 32768≤b "candidate_vto_copy_20") (wFit : 2048≤b "candidate_vto_copy_21")
    (oFit : 65536≤b "candidate_vmm_15") :
    ∃ t, Trace (model rest) b (widthCandidate166 rows cols).surfaceBody s t ∧
      MatrixFrame "candidate_vmm_15" s t ∧ (t.mem "candidate_vmm_15" (row.val*64+col.val)=(f32 (dotRange 288 32 zero32))) := by
  let a := prepareCandidate166 rest rows cols s
  let valid := preparedCandidate166 rest rows cols s
  let t := workCandidate166 rest rows cols a.val valid
  have i : Trace (model rest) b (startCandidate166 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate166 rest rows cols s b⟩
  have w : Trace (model rest) b (bodyCandidate166 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate166 rest rows cols a.val valid b rowsFit colsFit aFit wFit oFit⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate166; rfl
  have lhs : ∀ i, i<32 → a.val.mem "candidate_vto_copy_20" (i*1024+1) = f32 (FP.cast .fp32 .ieeeValue unit16) := by
    intro i inside
    rw [mem]
    exact weights i inside
  have rhs : ∀ i, i<32 → a.val.mem "candidate_vto_copy_21" (i*64) = f32 (FP.cast .fp32 .ieeeValue (rowInput (288+i))) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  refine ⟨t.val,?_,?_,wordCandidate166 rest rows cols a.val valid colsFit lhs rhs row col rowIndex colIndex⟩
  · rw [splitCandidate166]
    exact i.concat w
  · intro r off different
    exact (frameCandidate166Matrix rest rows cols a.val valid r off different).trans (congrFun (congrFun mem r) off)

theorem observeCandidate166Matrix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (weights : ∀ i, i < 32 → s.mem "candidate_vto_copy_20" (i*1024+1) = f32 (FP.cast .fp32 .ieeeValue unit16))
    (inputs : ∀ i, i < 32 → s.mem "candidate_vto_copy_21" (i*64) = f32 (FP.cast .fp32 .ieeeValue (rowInput (288+i))))
    (aFit : 32768≤b "candidate_vto_copy_20") (wFit : 2048≤b "candidate_vto_copy_21")
    (oFit : 65536≤b "candidate_vmm_15") :
    ∃ t, Trace (model rest) b candidate166.surfaceBody s t ∧
      MatrixFrame "candidate_vmm_15" s t ∧ (t.mem "candidate_vmm_15" 64=(f32 (dotRange 288 32 zero32))) := by
  obtain ⟨t,ran,frame,seen⟩ := observeCandidate166MatrixAt rest b 1024 64 s (by decide) (by decide) (⟨1, by decide⟩ : Fin 1024) (⟨0, by decide⟩ : Fin 64) rfl rfl
    weights inputs aFit wFit oFit
  exact ⟨t,widthCandidate166_exact ▸ ran,frame,seen⟩

#axiomsClean observeCandidate166Matrix
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

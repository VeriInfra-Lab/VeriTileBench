import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixOriginal32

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

theorem wordOriginal32 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal32 rows cols s) (fit : cols≤64)
    (weights : ∀ i, i < 320 → s.mem "vto_copy_3" (i*1024+1) = bf unit16)
    (inputs : ∀ i, i < 320 → s.mem "input0" (i*64) = bf (inputWord (i*64)))
    (row : Fin rows) (col : Fin cols) (rowIndex : row.val=1) (colIndex : col.val=0) :
    (workOriginal32 rest rows cols s axes).val.mem "vmm_1" (row.val*64+col.val)=bf (FP.cast .bf16 .ieeeValue (dotRange 0 320 zero32)) := by
  simp only [workOriginal32]
  refine (State.scatter_readback (shape:=[rows,cols]) "vmm_1" (fun j=>j.1.val*64+j.2.1.val)
    _ _ (row,col,PUnit.unit) (weight_injective fit)).trans ?_
  apply wordGradient16 rest _ _ row col 0
  · intro i
    have bound := i.isLt
    simp only [rowIndex, Nat.one_mod, Nat.mod_eq_of_lt bound]
    rw [weights _ bound,read_bf]
  · intro i
    have bound := i.isLt
    simp only [colIndex, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt bound]
    rw [inputs _ bound,read_bf]
    simp [inputWord]

theorem frameOriginal32Matrix (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal32 rows cols s) : MatrixFrame "vmm_1" s (workOriginal32 rest rows cols s axes).val := by
  intro r i other
  simp only [workOriginal32]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_1"
    (fun j=>j.1.val*64+j.2.1.val) _ _ r i (Or.inl other) _

attribute [local irreducible] prepareOriginal32 workOriginal32 in
theorem observeOriginal32MatrixAt (rest : Algebra Word) (b : RegionName→Nat) (rows cols : Nat) (s : State Word)
    (rowsFit : rows≤1024) (colsFit : cols≤64)
    (row : Fin rows) (col : Fin cols) (rowIndex : row.val=1) (colIndex : col.val=0)
    (weights : ∀ i, i < 320 → s.mem "vto_copy_3" (i*1024+1) = bf unit16)
    (inputs : ∀ i, i < 320 → s.mem "input0" (i*64) = bf (inputWord (i*64)))
    (aFit : 327680≤b "vto_copy_3") (wFit : 20480≤b "input0")
    (oFit : 65536≤b "vmm_1") :
    ∃ t, Trace (model rest) b (widthOriginal32 rows cols).surfaceBody s t ∧
      MatrixFrame "vmm_1" s t ∧ (t.mem "vmm_1" (row.val*64+col.val)=(bf (FP.cast .bf16 .ieeeValue (dotRange 0 320 zero32)))) := by
  let a := prepareOriginal32 rest rows cols s
  let valid := preparedOriginal32 rest rows cols s
  let t := workOriginal32 rest rows cols a.val valid
  have i : Trace (model rest) b (startOriginal32 rows cols) s a.val :=
    ⟨a.property,safePrepareOriginal32 rest rows cols s b⟩
  have w : Trace (model rest) b (bodyOriginal32 rows cols) a.val t.val :=
    ⟨t.property,safeWorkOriginal32 rest rows cols a.val valid b rowsFit colsFit aFit wFit oFit⟩
  have mem : a.val.mem=s.mem := by unfold a prepareOriginal32; rfl
  have lhs : ∀ i, i<320 → a.val.mem "vto_copy_3" (i*1024+1) = bf unit16 := by
    intro i inside
    rw [mem]
    exact weights i inside
  have rhs : ∀ i, i<320 → a.val.mem "input0" (i*64) = bf (inputWord (i*64)) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  refine ⟨t.val,?_,?_,wordOriginal32 rest rows cols a.val valid colsFit lhs rhs row col rowIndex colIndex⟩
  · rw [splitOriginal32]
    exact i.concat w
  · intro r off different
    exact (frameOriginal32Matrix rest rows cols a.val valid r off different).trans (congrFun (congrFun mem r) off)

theorem observeOriginal32Matrix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (weights : ∀ i, i < 320 → s.mem "vto_copy_3" (i*1024+1) = bf unit16)
    (inputs : ∀ i, i < 320 → s.mem "input0" (i*64) = bf (inputWord (i*64)))
    (aFit : 327680≤b "vto_copy_3") (wFit : 20480≤b "input0")
    (oFit : 65536≤b "vmm_1") :
    ∃ t, Trace (model rest) b original32.surfaceBody s t ∧
      MatrixFrame "vmm_1" s t ∧ (t.mem "vmm_1" 64=(bf (FP.cast .bf16 .ieeeValue (dotRange 0 320 zero32)))) := by
  obtain ⟨t,ran,frame,seen⟩ := observeOriginal32MatrixAt rest b 1024 64 s (by decide) (by decide) (⟨1, by decide⟩ : Fin 1024) (⟨0, by decide⟩ : Fin 64) rfl rfl
    weights inputs aFit wFit oFit
  exact ⟨t,widthOriginal32_exact ▸ ran,frame,seen⟩

#axiomsClean observeOriginal32Matrix
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

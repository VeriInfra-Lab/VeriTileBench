import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixCandidate14
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.ValueDotWords

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def candidateProbMatrix (s : State Word) : Values Word .bf16 [rows,128] :=
  fun i =>
    let n := i.1.val*128+i.2.1.val
    (s.mem "candidate_vto_copy_4" ((n/16384%8)*16384+(n/128%128)*128+i.2.1.val%128)).read .bf16

def candidateValueMatrix (s : State Word) : Values Word .bf16 [128,cols] :=
  fun i =>
    let n := i.1.val*512+i.2.1.val
    (s.mem "input3" ((n/512%128)*512+i.2.1.val%512)).read .bf16

def candidateValueAddress (i : TileIndex [rows,cols]) : Nat := i.1.val*512+i.2.1.val

theorem candidate_value_address_injective (fit : cols ≤ 512) :
    Function.Injective (candidateValueAddress : TileIndex [rows,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [candidateValueAddress] at same
  rw [show ri=rj from Fin.ext (by omega),show ci=cj from Fin.ext (by omega)]

def candidateValueCell (rest : Algebra Word) (s : State Word) (i : TileIndex [rows,cols]) : Cell Word :=
  Cell.mk .bf16 ((arithmetic rest).cast none .fp32 .bf16
    (values (scalar (arithmetic rest)) .bf16 .bf16 []
      (candidateProbMatrix s) (candidateValueMatrix s) i))

theorem candidate_value_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate14 rows cols s) (fits : cols ≤ 512) (i : TileIndex [rows,cols]) :
    (workCandidate14 rest rows cols s axes).val.mem "candidate_vmm" (candidateValueAddress i) =
      candidateValueCell rest s i := by
  simp only [workCandidate14]
  refine (State.scatter_readback (shape := [rows,cols]) "candidate_vmm"
    (fun j => j.1.val*512+j.2.1.val) _ _ i (candidate_value_address_injective fits)).trans ?_
  unfold candidateValueCell candidateProbMatrix candidateValueMatrix scalar
  rfl

def CandidateWeights (s : State Word) : Prop :=
  ∀ j : Fin 128, s.mem "candidate_vto_copy_4" j.val = bf16Cell (if j.val=0 then unit16 else plus16)

attribute [local irreducible] dotWords16 in
theorem candidate_value_is_zero (rest : Algebra Word) (s : State Word)
    (row : Fin rows) (col : Fin cols) (firstRow : row.val=0)
    (weights : CandidateWeights s) (value : ∀ i, s.mem "input3" i=bf16Cell plus16) :
    candidateValueCell rest s (row,col,PUnit.unit)=bf16Cell plus16 := by
  have probability (lane : Fin 128) :
      (candidateProbMatrix s (row,lane,PUnit.unit)).bf=(if lane.val=0 then unit16 else plus16) := by
    have big : lane.val/16384%8=0 := by have := lane.isLt; omega
    have seq : lane.val/128%128=0 := by have := lane.isLt; omega
    have idx : lane.val%128=lane.val := Nat.mod_eq_of_lt lane.isLt
    simp only [candidateProbMatrix,firstRow,Nat.zero_mul,Nat.zero_add,big,seq,idx,
      weights lane,read_bf16_cell,VeriTile.Triton.FP.PermutePair.store16]
  have zero (lane : Fin 128) : (candidateValueMatrix s (lane,col,PUnit.unit)).bf=plus16 := by
    simp only [candidateValueMatrix,value,read_bf16_cell,VeriTile.Triton.FP.PermutePair.store16]
  unfold candidateValueCell
  rw [ordered_dot_bf16,finite_value_dot _ _ row col probability zero]
  change bf16Cell (FP.cast .bf16 .ieeeValue zero32)=_
  rw [show FP.cast .bf16 .ieeeValue zero32=plus16 by decide +kernel]

attribute [local irreducible] prepareCandidate14 workCandidate14 in
theorem execute_candidate_value_at (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows cols : Nat) (row : Fin rows) (col : Fin cols) (rowZero : row.val=0)
    (rowsFit : rows≤1024) (colsFit : cols≤512)
    (weights : CandidateWeights s) (value : ∀ i, s.mem "input3" i=bf16Cell plus16)
    (pFit : 131072 ≤ b "candidate_vto_copy_4") (vFit : 131072 ≤ b "input3")
    (outFit : 524288 ≤ b "candidate_vmm") :
    ∃ t, Trace (model rest) b (widthCandidate14 rows cols).surfaceBody s t ∧
      t.mem "candidate_vmm" (candidateValueAddress (row,col,PUnit.unit)) = bf16Cell plus16 := by
  let a := prepareCandidate14 rest rows cols s
  let ok := preparedCandidate14 rest rows cols s
  let t := workCandidate14 rest rows cols a.val ok
  have before : Trace (model rest) b (startCandidate14 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate14 rest rows cols s b⟩
  have after : Trace (model rest) b (bodyCandidate14 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate14 rest rows cols a.val ok b rowsFit colsFit pFit vFit outFit⟩
  have preserved : a.val.mem=s.mem := by unfold a prepareCandidate14; rfl
  have probability : CandidateWeights a.val := by intro j; rw [preserved]; exact weights j
  have valuesZero : ∀ i, a.val.mem "input3" i=bf16Cell plus16 := by intro i; rw [preserved]; exact value i
  refine ⟨t.val,?_,?_⟩
  · rw [splitCandidate14]
    exact before.concat after
  · have read := candidate_value_at rest rows cols a.val ok colsFit (row,col,PUnit.unit)
    exact read.trans (candidate_value_is_zero rest a.val row col rowZero probability valuesZero)

theorem execute_candidate_value (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (weights : CandidateWeights s) (value : ∀ i, s.mem "input3" i=bf16Cell plus16)
    (pFit : 131072 ≤ b "candidate_vto_copy_4") (vFit : 131072 ≤ b "input3")
    (outFit : 524288 ≤ b "candidate_vmm") :
    ∃ t, Trace (model rest) b candidate14.surfaceBody s t ∧ t.mem "candidate_vmm" 0 = bf16Cell plus16 := by
  simpa only [widthCandidate14_exact, candidateValueAddress, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
    using execute_candidate_value_at rest b s 1024 512 0 0 rfl (by decide) (by decide)
      weights value pFit vFit outFit

#axiomsClean candidate_value_address_injective
#axiomsClean candidate_value_at
#axiomsClean candidate_value_is_zero
#axiomsClean execute_candidate_value_at
#axiomsClean execute_candidate_value
end
end VeriTile.Triton.FP.FA4MLA.Prefill

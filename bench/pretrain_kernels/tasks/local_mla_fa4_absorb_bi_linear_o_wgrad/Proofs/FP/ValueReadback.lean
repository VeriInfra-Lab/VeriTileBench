import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ValueAccumulator
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SoftmaxReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot64
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot79

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs model bf read_bf dot_zero_literal arithmetic)
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_words)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 21000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] values

def ZeroProduct (cell : Cell Word) : Prop :=
  ∃ word : FP.Value .fp32,
    cell = bf (FP.cast .bf16 .ieeeValue word) ∧ ValueAccumulator.zero_after_narrowing word

def ZeroProducts (s : State Word) (region : RegionName) (size : Nat) : Prop :=
  ∀ offset < size, ZeroProduct (s.mem region offset)

theorem mul_read_zero {cell : Cell Word} (checked : ZeroProduct cell) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (cell.read .bf16).bf)
      (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  obtain ⟨word,rfl,product⟩ := checked
  rw [read_bf]
  exact product

theorem cast_readback (rest : Algebra Word) {cell : Cell Word} (checked : ZeroProduct cell) :
    ZeroProduct (Cell.mk .bf16 ((model rest).cast none .bf16 .bf16 (cell.read .bf16))) := by
  obtain ⟨word,rfl,product⟩ := checked
  rw [read_bf]
  exact ⟨word,rfl,product⟩

private theorem dot_product {m n : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [m,128]) (rhs : Values Word .bf16 [128,n]) (i : TileIndex [m,n])
    (row : Fin 128) (weights : ∀ lane : Fin 128, lhs (i.1,lane,PUnit.unit) =
      store16 (FP.cast .bf16 .ieeeValue (CausalProbability.probability row lane)))
    (latent : ∀ lane : Fin 128, rhs (lane,i.2.1,PUnit.unit) = store16 ScoreWitness.keyLatent) :
    ZeroProduct (Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i))) := by
  rcases i with ⟨r,c,⟨⟩⟩
  let product (lane : Fin 128) :=
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (r,lane,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (lane,c,PUnit.unit)).bf)
  have products (lane : Fin 128) : product lane =
      FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (CausalProbability.probability row lane)))
        (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) := by
    simp only [product,weights,latent]
    rfl
  have folded : values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs (r,c,PUnit.unit) =
      store32 ((List.finRange 128).foldl (fun acc lane => FP.add .ieeeValue acc (product lane)) zero32) := by
    simp only [values,dot_zero_literal]
    exact foldl_words (List.finRange 128) product zero32
  rw [folded]
  refine ⟨_,rfl,?_⟩
  simp only [products]
  exact ValueAccumulator.probability_value_sum row

private theorem injective_address (m n : Nat) (cols : n ≤ 512) :
    Function.Injective (fun i : TileIndex [m,n] => i.1.val * 512 + i.2.1.val) := by
  intro x y equal
  change x.1.val * 512 + x.2.1.val = y.1.val * 512 + y.2.1.val at equal
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def probability_addr (row lane : Nat) : Nat :=
  let a := row * 128 + lane
  a / 16384 % 8 * 16384 + a / 128 % 128 * 128 + lane % 128

private def latent_addr (lane col : Nat) : Nat :=
  let a := lane * 512 + col
  a / 512 % 128 * 512 + col % 512

private theorem probability_load (s : State Word) (r : RegionName)
    (weights : MemoryAs s r 131072 SoftmaxReadback.narrowed)
    (row lane : Nat) (rowFit : row < 1024) (laneFit : lane < 128) :
    (s.mem r (probability_addr row lane)).read .bf16 =
      store16 (FP.cast .bf16 .ieeeValue
        (CausalProbability.probability ⟨row % 128, Nat.mod_lt _ (by decide)⟩ ⟨lane,laneFit⟩)) := by
  have address : probability_addr row lane = row * 128 + lane := by
    dsimp only [probability_addr]
    omega
  have matchesRow : SoftmaxReadback.query (row * 128 + lane) =
      (⟨row % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) := by
    apply Fin.ext
    unfold SoftmaxReadback.query
    dsimp
    omega
  have matchesLane : SoftmaxReadback.key (row * 128 + lane) = ⟨lane,laneFit⟩ := by
    apply Fin.ext
    unfold SoftmaxReadback.key
    dsimp
    omega
  rw [address,weights _ (by omega)]
  unfold SoftmaxReadback.narrowed
  rw [read_bf,matchesRow,matchesLane]

private theorem matrix_word {m n : Nat} (rest : Algebra Word) (s : State Word)
    (region : RegionName) (base : Nat) (i : TileIndex [m,n]) (rows : m ≤ 1024) (cols : n ≤ 512)
    (baseBound : base ≤ 65536)
    (weights : MemoryAs s region 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ZeroProduct (Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 []
        (fun j : TileIndex [m,128] => (s.mem region (probability_addr j.1.val j.2.1.val)).read .bf16)
        (fun j : TileIndex [128,n] => (s.mem "candidate_vto_copy_19"
          (latent_addr j.1.val j.2.1.val + base)).read .bf16) i))) := by
  have colFit := i.2.1.isLt.trans_le cols
  apply dot_product rest _ _ i ⟨i.1.val % 128, Nat.mod_lt _ (by decide)⟩
  · intro lane
    exact probability_load s region weights _ _ (i.1.isLt.trans_le rows) lane.isLt
  · intro lane
    have inside : latent_addr lane.val i.2.1.val + base < 131072 := by
      have laneFit := lane.isLt
      dsimp only [latent_addr]
      omega
    rw [latent _ inside,read_bf]

private theorem first_word (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : ValueDot64.Axes m n s)
    (rows : m ≤ 1024) (cols : n ≤ 512)
    (weights : MemoryAs s "candidate_vto_copy_24" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (i : TileIndex [m,n]) :
    ZeroProduct ((ValueDot64.work rest m n s axes).val.mem "candidate_vmm_4" (i.1.val*512+i.2.1.val)) := by
  simp only [ValueDot64.work]
  erw [State.scatter_readback "candidate_vmm_4" (fun j : TileIndex [m,n] => j.1.val*512+j.2.1.val)
    _ _ i (injective_address m n cols)]
  exact matrix_word rest s "candidate_vto_copy_24" 0 i rows cols (by decide) weights latent

private theorem second_word (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : ValueDot79.Axes m n s)
    (rows : m ≤ 1024) (cols : n ≤ 512)
    (weights : MemoryAs s "candidate_vto_copy_29" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (i : TileIndex [m,n]) :
    ZeroProduct ((ValueDot79.work rest m n s axes).val.mem "candidate_vmm_6" (i.1.val*512+i.2.1.val)) := by
  simp only [ValueDot79.work]
  erw [State.scatter_readback "candidate_vmm_6" (fun j : TileIndex [m,n] => j.1.val*512+j.2.1.val)
    _ _ i (injective_address m n cols)]
  exact matrix_word rest s "candidate_vto_copy_29" 65536 i rows cols (by decide) weights latent

private theorem frame_first (rest : Algebra Word) (m n : Nat) (s : State Word)
    (axes : ValueDot64.Axes m n s) (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (r : RegionName) (off : Nat) (outside : r ≠ "candidate_vmm_4" ∨ 524288 ≤ off) :
    (ValueDot64.work rest m n s axes).val.mem r off = s.mem r off := by
  simp only [ValueDot64.work]
  exact State.scatter_frame "candidate_vmm_4" (fun i : TileIndex [m,n] => i.1.val * 512 + i.2.1.val)
    _ _ r off (outside.imp_right fun far i _ => by
      change off ≠ i.1.val * 512 + i.2.1.val
      have row := i.1.isLt
      have column := i.2.1.isLt
      omega) _

attribute [local irreducible] ValueDot64.prepare ValueDot64.work in
private theorem execute_first_at (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (m n : Nat) (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (weights : MemoryAs s "candidate_vto_copy_24" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weightFit : 131072 ≤ b "candidate_vto_copy_24") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b (ValueDot64.code m n).surfaceBody s t ∧
      (∀ i : TileIndex [m,n], ZeroProduct (t.mem "candidate_vmm_4" (i.1.val * 512 + i.2.1.val))) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmm_4" ∨ 524288 ≤ i → t.mem r i = s.mem r i) := by
  let a := ValueDot64.prepare rest m n s
  let axes := ValueDot64.prepared rest m n s
  let t := ValueDot64.work rest m n a.val axes
  have same : a.val.mem = s.mem := ValueDot64.prepare_mem rest m n s
  have first : Trace (model rest) b (ValueDot64.start m n) s a.val :=
    ⟨a.property, ValueDot64.safePrepare rest m n s b⟩
  have dot : Trace (model rest) b (ValueDot64.body m n) a.val t.val :=
    ⟨t.property, ValueDot64.safeWork rest m n a.val axes b rowsFit colsFit weightFit latentFit outFit⟩
  have w : MemoryAs a.val "candidate_vto_copy_24" 131072 SoftmaxReadback.narrowed := by
    intro index inside
    rw [same]
    exact weights index inside
  have v : MemoryAs a.val "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent) := by
    intro index inside
    rw [same]
    exact latent index inside
  refine ⟨t.val, ?_, first_word rest m n a.val axes rowsFit colsFit w v, ?_⟩
  · rw [ValueDot64.split]
    exact first.concat dot
  · intro r off away
    exact (frame_first rest m n a.val axes rowsFit colsFit r off away).trans (congrFun (congrFun same r) off)

theorem execute_first (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (weights : MemoryAs s "candidate_vto_copy_24" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weightFit : 131072 ≤ b "candidate_vto_copy_24") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 335).take 8) s t ∧
      ZeroProducts t "candidate_vmm_4" 524288 ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmm_4" ∨ 524288 ≤ i → t.mem r i = s.mem r i) := by
  obtain ⟨t, ran, words, frame⟩ := execute_first_at rest b s 1024 512 (Nat.le_refl _) (Nat.le_refl _)
    weights latent weightFit latentFit outFit
  refine ⟨t, by simpa only [ValueDot64.code_exact] using ran, ?_, frame⟩
  intro off inside
  let i : TileIndex [1024,512] := (⟨off / 512,by omega⟩,⟨off % 512,by omega⟩,PUnit.unit)
  have address : i.1.val * 512 + i.2.1.val = off := by dsimp only [i]; omega
  exact Eq.mp (congrArg (fun j => ZeroProduct (t.mem "candidate_vmm_4" j)) address) (words i)

#axiomsClean execute_first

private theorem frame_second (rest : Algebra Word) (m n : Nat) (s : State Word)
    (axes : ValueDot79.Axes m n s) (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (r : RegionName) (off : Nat) (outside : r ≠ "candidate_vmm_6" ∨ 524288 ≤ off) :
    (ValueDot79.work rest m n s axes).val.mem r off = s.mem r off := by
  simp only [ValueDot79.work]
  exact State.scatter_frame "candidate_vmm_6" (fun i : TileIndex [m,n] => i.1.val * 512 + i.2.1.val)
    _ _ r off (outside.imp_right fun far i _ => by
      change off ≠ i.1.val * 512 + i.2.1.val
      have row := i.1.isLt
      have column := i.2.1.isLt
      omega) _

attribute [local irreducible] ValueDot79.prepare ValueDot79.work in
private theorem execute_second_at (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (m n : Nat) (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (weights : MemoryAs s "candidate_vto_copy_29" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weightFit : 131072 ≤ b "candidate_vto_copy_29") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b (ValueDot79.code m n).surfaceBody s t ∧
      (∀ i : TileIndex [m,n], ZeroProduct (t.mem "candidate_vmm_6" (i.1.val * 512 + i.2.1.val))) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmm_6" ∨ 524288 ≤ i → t.mem r i = s.mem r i) := by
  let a := ValueDot79.prepare rest m n s
  let axes := ValueDot79.prepared rest m n s
  let t := ValueDot79.work rest m n a.val axes
  have same : a.val.mem = s.mem := ValueDot79.prepare_mem rest m n s
  have first : Trace (model rest) b (ValueDot79.start m n) s a.val :=
    ⟨a.property, ValueDot79.safePrepare rest m n s b⟩
  have dot : Trace (model rest) b (ValueDot79.body m n) a.val t.val :=
    ⟨t.property, ValueDot79.safeWork rest m n a.val axes b rowsFit colsFit weightFit latentFit outFit⟩
  have w : MemoryAs a.val "candidate_vto_copy_29" 131072 SoftmaxReadback.narrowed := by
    intro index inside
    rw [same]
    exact weights index inside
  have v : MemoryAs a.val "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent) := by
    intro index inside
    rw [same]
    exact latent index inside
  refine ⟨t.val, ?_, second_word rest m n a.val axes rowsFit colsFit w v, ?_⟩
  · rw [ValueDot79.split]
    exact first.concat dot
  · intro r off away
    exact (frame_second rest m n a.val axes rowsFit colsFit r off away).trans (congrFun (congrFun same r) off)

theorem execute_second (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (weights : MemoryAs s "candidate_vto_copy_29" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weightFit : 131072 ≤ b "candidate_vto_copy_29") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 418).take 8) s t ∧
      ZeroProducts t "candidate_vmm_6" 524288 ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmm_6" ∨ 524288 ≤ i → t.mem r i = s.mem r i) := by
  obtain ⟨t, ran, words, frame⟩ := execute_second_at rest b s 1024 512 (Nat.le_refl _) (Nat.le_refl _)
    weights latent weightFit latentFit outFit
  refine ⟨t, by simpa only [ValueDot79.code_exact] using ran, ?_, frame⟩
  intro off inside
  let i : TileIndex [1024,512] := (⟨off / 512,by omega⟩,⟨off % 512,by omega⟩,PUnit.unit)
  have address : i.1.val * 512 + i.2.1.val = off := by dsimp only [i]; omega
  exact Eq.mp (congrArg (fun j => ZeroProduct (t.mem "candidate_vmm_6" j)) address) (words i)

#axiomsClean execute_second

#axiomsClean mul_read_zero
#axiomsClean cast_readback

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidatePreparationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateGradientProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReferenceGradientProjection (Axes prepare axes_ready evaluate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices values Transfers

private abbrev limits := BufferBounds.bounds

private def names : Renaming :=
  ⟨([("r62_row", "r51_row"), ("r62_col", "r51_col"), ("r62_lane", "r51_lane"),
     ("r62_left", "r51_left"), ("r62_right", "r51_right"), ("r62_value", "r51_value")] :
      List (RegName × RegName)).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    (Equiv.swap ("vto_copy_6" : RegionName) "candidate_vto_copy_6").trans
      (Equiv.swap "vmm_5" "candidate_vmm_8")⟩

private theorem source :
    ProgramCorrespondence names ((SourceLayout.original.drop 328).take 8)
      ((SourceLayout.candidate.drop 266).take 8) := by
  prove_reduction_correspondence

private theorem capacity (r : RegionName)
    (used : r ∈ (["input1", "vto_copy_6", "vmm_5"] : List RegionName)) :
    limits r = sourceBounds names limits r := by
  have checked : (["input1", "vto_copy_6", "vmm_5"] : List RegionName).all
      (fun p => decide (limits p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem transfer (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) ((SourceLayout.original.drop 328).take 8) := by
  prove_bound_transfer capacity

private def address (row col : Nat) := row * 1024 + col

private theorem address_injective (rows cols : Nat) (fit : cols ≤ 1024) :
    Function.Injective (fun i : TileIndex [rows, cols] => address i.1.val i.2.1.val) := by
  intro ⟨r, c, u⟩ ⟨r', c', u'⟩ equal
  have bounded := c.isLt
  have bounded' := c'.isLt
  change r.val * 1024 + c.val = r'.val * 1024 + c'.val at equal
  have sameRow : r = r' := Fin.ext (by omega)
  have sameCol : c = c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

private theorem zero_dot (M : Algebra Word) {rows cols : Nat}
    (left : Values Word .bf16 [rows, 512]) (right : Values Word .bf16 [512, cols])
    (i : TileIndex [rows, cols])
    (leftZero : ∀ l : Fin 512, left (i.1, l, PUnit.unit) = store16 plus16)
    (rightZero : ∀ l : Fin 512, right (l, i.2.1, PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model M).cast none .fp32 .bf16
      (values (scalar (arithmetic M)) .bf16 .bf16 [] left right i)) = bf plus16 := by
  have products (l : Fin 512) :
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1, l, PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (right (l, i.2.1, PUnit.unit)).bf) = zero32 := by
    rw [leftZero, rightZero]
    decide +kernel
  rw [sparse_dot_bf16 M (show 0 < 512 by decide) left right i zero32
    (products _) (fun l _ => products l) zero_ones.2.2.2.2.2.2.2 zero_ones.2.2.2.2.2.2.2]
  exact congrArg bf nan_propagation.2.2.2.2.2

private theorem readback (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16))
    (i : TileIndex [rows, cols]) :
    (evaluate M rows cols s axes).val.mem "vmm_5" (address i.1.val i.2.1.val) = bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback (shape := [rows, cols]) "vmm_5"
    (fun j => address j.1.val j.2.1.val) _ _ i (address_injective rows cols colsFit)]
  try dsimp only
  have rowBound := i.1.isLt
  have colBound := i.2.1.isLt
  apply zero_dot M
  · intro l
    have laneBound := l.isLt
    rw [gradient _ (by omega), read_bf]
  · intro l
    have laneBound := l.isLt
    rw [weight _ (by omega), read_bf]

attribute [local irreducible] prepare evaluate relabel in
theorem execute (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 266).take 8) s t ∧
      MemoryAs t "candidate_vmm_8" 262144 (fun _ => bf plus16) := by
  let p := relabel names.symm s
  let a := prepare M 256 1024 p
  let axes := axes_ready M 256 1024 p
  let t := evaluate M 256 1024 a.val axes
  have initial : Trace (model M) limits (ReferenceGradientProjection.axesCode 256 1024) p a.val :=
    ⟨a.property, ReferenceGradientProjection.prepare_safe M 256 1024 p limits⟩
  have work : Trace (model M) limits (ReferenceGradientProjection.bodyCode 256 1024) a.val t.val :=
    ⟨t.property, ReferenceGradientProjection.evaluate_safe M 256 1024 a.val axes limits
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have direct :
      Trace (model M) limits (ReferenceGradientProjection.code 256 1024).surfaceBody p t.val :=
    (ReferenceGradientProjection.partition 256 1024).symm ▸ initial.concat work
  have donor : Trace (model M) limits ((SourceLayout.original.drop 328).take 8) p t.val :=
    ReferenceGradientProjection.code_exact ▸ direct
  have aMem : a.val.mem = p.mem := by unfold a prepare; rfl
  have sourceGradient : MemoryAs a.val "input1" 131072 (fun _ => bf plus16) := by
    intro i inside
    rw [aMem]
    exact source_memory (names := names) (by decide +kernel) gradient i inside
  have sourceWeight : MemoryAs a.val "vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i inside
    rw [aMem]
    exact source_memory (names := names) (by decide +kernel) weight i inside
  have output : MemoryAs t.val "vmm_5" 262144 (fun _ => bf plus16) := by
    intro i inside
    let j : TileIndex [256, 1024] :=
      (⟨i / 1024, by omega⟩, ⟨i % 1024, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
    have atIndex : address j.1.val j.2.1.val = i := by dsimp [address, j]; omega
    rw [← atIndex]
    exact readback M 256 1024 a.val axes (by decide) (by decide) sourceGradient sourceWeight j
  obtain ⟨ran, safe⟩ := source.transfer (model M) limits s t.val donor.ran
    (trace (model M) limits (sourceBounds names limits) _ (transfer (model M)) _ donor.safe)
  exact ⟨relabel names t.val, ⟨ran, safe⟩,
    target_memory (names := names) (by decide +kernel) output⟩

#axiomsClean source
#axiomsClean transfer
#axiomsClean zero_dot
#axiomsClean readback
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateGradientProjection

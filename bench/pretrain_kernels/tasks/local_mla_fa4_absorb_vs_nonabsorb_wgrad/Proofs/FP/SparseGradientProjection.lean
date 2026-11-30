import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidatePreparationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseProjection.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseProjection.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseGradientProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_sink_dsink
open ReferenceGradientProjection (Axes prepare axes_ready evaluate)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices values

private abbrev donorBounds := ReferenceSparseProjection.former
private abbrev donorBody := ReferenceSparseProjection.donorBody

def projectedWeight (i : Nat) := if i = 0 then one16 else plus16
def projectedGradient (i : Nat) := if i = 1024 then one16 else plus16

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

private theorem sparse_dot (M : Algebra Word) {rows cols : Nat}
    (left : Values Word .bf16 [rows, 512]) (right : Values Word .bf16 [512, cols])
    (i : TileIndex [rows, cols])
    (lhs : ∀ l : Fin 512, left (i.1, l, PUnit.unit) =
      store16 (if i.1.val = 1 ∧ l.val = 0 then one16 else plus16))
    (rhs : ∀ l : Fin 512, right (l, i.2.1, PUnit.unit) =
      store16 (if l.val = 0 ∧ i.2.1.val = 0 then one16 else plus16)) :
    Cell.mk .bf16 ((model M).cast none .fp32 .bf16
      (values (scalar (arithmetic M)) .bf16 .bf16 [] left right i)) =
      bf (if i.1.val = 1 ∧ i.2.1.val = 0 then one16 else plus16) := by
  let word := if i.1.val = 1 ∧ i.2.1.val = 0 then one32 else zero32
  have first : FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (left (i.1, (0 : Fin 512), PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right ((0 : Fin 512), i.2.1, PUnit.unit)).bf) = word := by
    rw [lhs, rhs]
    by_cases row : i.1.val = 1 <;> by_cases col : i.2.1.val = 0 <;>
      simp only [word, Fin.val_zero, row, col, true_and, and_true, false_and, and_false, if_true, if_false] <;>
      decide +kernel
  have remaining (l : Fin 512) (other : l.val ≠ 0) : FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (left (i.1, l, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right (l, i.2.1, PUnit.unit)).bf) = zero32 := by
    rw [lhs, rhs]
    simp only [other, and_false, false_and, if_false]
    decide +kernel
  have start : FP.add .ieeeValue zero32 word = word := by
    unfold word
    split <;> decide +kernel
  have stop : FP.add .ieeeValue word zero32 = word := by
    unfold word
    split <;> decide +kernel
  rw [sparse_dot_bf16 M (by decide : 0 < 512) left right i word first remaining start stop]
  change bf (FP.cast .bf16 .ieeeValue word) = _
  by_cases active : i.1.val = 1 ∧ i.2.1.val = 0
  · rw [if_pos active]
    exact congrArg bf (by unfold word; rw [if_pos active]; decide +kernel)
  · rw [if_neg active]
    exact congrArg bf (by unfold word; rw [if_neg active]; decide +kernel)

private theorem readback (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i)))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun i => bf (projectedWeight i)))
    (i : TileIndex [rows, cols]) :
    (evaluate M rows cols s axes).val.mem "vmm_5" (address i.1.val i.2.1.val) =
      bf (if i.1.val = 1 ∧ i.2.1.val = 0 then one16 else plus16) := by
  simp only [evaluate]
  erw [State.scatter_readback (shape := [rows, cols]) "vmm_5"
    (fun j => address j.1.val j.2.1.val) _ _ i (address_injective rows cols colsFit)]
  try dsimp only
  have rowBound := i.1.isLt
  have colBound := i.2.1.isLt
  apply sparse_dot M
  · intro l
    have laneBound := l.isLt
    rw [gradient _ (by omega), read_bf]
    unfold SparseUpstream.upstream
    have index : (((i.1.val * 512 + l.val) / 65536) % 2) * 65536 +
        (((i.1.val * 512 + l.val) / 512) % 128) * 512 + l.val % 512 =
        i.1.val * 512 + l.val := by omega
    have selected : (i.1.val * 512 + l.val = 512) ↔ i.1.val = 1 ∧ l.val = 0 := by omega
    rw [index]
    simp only [selected]
    exact congrArg store16 (if_congr Iff.rfl (by decide +kernel) rfl)
  · intro l
    have laneBound := l.isLt
    rw [weight _ (by omega), read_bf]
    unfold projectedWeight
    have selected : l.val % 512 * 1024 + i.2.1.val % 1024 = 0 ↔
        l.val = 0 ∧ i.2.1.val = 0 := by omega
    rw [if_congr selected rfl rfl]

attribute [local irreducible] evaluate in
private theorem full_readback (M : Algebra Word) (s : State Word) (axes : Axes 256 1024 s)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i)))
    (weights : MemoryAs s "vto_copy_6" 524288 (fun i => bf (projectedWeight i))) :
    MemoryAs (evaluate M 256 1024 s axes).val "vmm_5" 262144 (fun i => bf (projectedGradient i)) := by
  intro i bound
  let row : Fin 256 := ⟨i / 1024, by omega⟩
  let col : Fin 1024 := ⟨i % 1024, by omega⟩
  have word := readback M 256 1024 s axes (by decide) (by decide) gradient weights (row, col, PUnit.unit)
  have offset : address row.val col.val = i := by dsimp [address, row, col]; omega
  have active : (row.val = 1 ∧ col.val = 0) ↔ i = 1024 := by dsimp [row, col]; omega
  have indexed := congrArg (fun j => (evaluate M 256 1024 s axes).val.mem "vmm_5" j) offset.symm
  have selected : (if row.val = 1 ∧ col.val = 0 then one16 else plus16) =
      projectedGradient i :=
    if_congr active rfl rfl
  exact indexed.trans (word.trans (congrArg bf selected))

attribute [local irreducible] prepare evaluate relabel in
private theorem common (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i)))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun i => bf (projectedWeight i))) :
    ∃ t, Trace (model M) donorBounds ((donorBody.drop 328).take 8) s t ∧
      MemoryAs t "vmm_5" 262144 (fun i => bf (projectedGradient i)) := by
  let a := prepare M 256 1024 s
  let axes := axes_ready M 256 1024 s
  let t := evaluate M 256 1024 a.val axes
  have first : Trace (model M) donorBounds (ReferenceGradientProjection.axesCode 256 1024) s a.val :=
    ⟨a.property, ReferenceGradientProjection.prepare_safe M 256 1024 s donorBounds⟩
  have work : Trace (model M) donorBounds (ReferenceGradientProjection.bodyCode 256 1024) a.val t.val :=
    ⟨t.property, ReferenceGradientProjection.evaluate_safe M 256 1024 a.val axes donorBounds
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have direct : Trace (model M) donorBounds (ReferenceGradientProjection.code 256 1024).surfaceBody s t.val :=
    (ReferenceGradientProjection.partition 256 1024).symm ▸ first.concat work
  have mem : a.val.mem = s.mem := by unfold a prepare; rfl
  have gradient' : MemoryAs a.val "input1" 131072 (fun i => bf (SparseUpstream.upstream i)) := by
    intro i inside
    rw [mem]
    exact gradient i inside
  have weight' : MemoryAs a.val "vto_copy_6" 524288 (fun i => bf (projectedWeight i)) := by
    intro i inside
    rw [mem]
    exact weight i inside
  have trace : Trace (model M) donorBounds ((donorBody.drop 328).take 8) s t.val :=
    ReferenceGradientProjection.code_exact ▸ direct
  exact ⟨t.val, trace, full_readback M a.val axes gradient' weight'⟩


attribute [local irreducible] relabel in
theorem original (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i)))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun i => bf (projectedWeight i))) :
    ∃ t, Trace (model M) BufferBounds.bounds ((Kernels.original.surfaceBody.drop 378).take 8) s t ∧
      MemoryAs t "vmm_4" 262144 (fun i => bf (projectedGradient i)) := by
  let names := ReferenceSparseProjection.names
  obtain ⟨t, ran, done⟩ := common M (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) gradient)
    (source_memory (names := names) (by decide +kernel) weight)
  exact ⟨relabel names t, ReferenceSparseProjection.Block.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) done⟩

attribute [local irreducible] relabel in
theorem candidate (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i)))
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf (projectedWeight i))) :
    ∃ t, Trace (model M) BufferBounds.bounds ((Kernels.candidate.surfaceBody.drop 256).take 8) s t ∧
      MemoryAs t "candidate_vmm_8" 262144 (fun i => bf (projectedGradient i)) := by
  let names := CandidateSparseProjection.names
  obtain ⟨t, ran, done⟩ := common M (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) gradient)
    (source_memory (names := names) (by decide +kernel) weight)
  exact ⟨relabel names t, CandidateSparseProjection.Block.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) done⟩

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseGradientProjection

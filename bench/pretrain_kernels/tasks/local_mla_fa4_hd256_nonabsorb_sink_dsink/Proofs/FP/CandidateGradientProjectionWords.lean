import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjectionWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReferenceGradientProjection (Axes prepare axes_ready evaluate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices values

def address (row col : Nat) := row * 2048 + col

private theorem address_injective (rows cols : Nat) (fit : cols ≤ 2048) :
    Function.Injective (fun i : TileIndex [rows, cols] => address i.1.val i.2.1.val) := by
  intro ⟨r, c, u⟩ ⟨r', c', u'⟩ equal
  have bounded := c.isLt
  have bounded' := c'.isLt
  change r.val * 2048 + c.val = r'.val * 2048 + c'.val at equal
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

theorem readback (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 2048)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16))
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

private theorem linear_readback (t : State Word)
    (cells : ∀ j : TileIndex [256, 2048],
      t.mem "vmm_5" (address j.1.val j.2.1.val) = bf plus16) :
    MemoryAs t "vmm_5" 524288 (fun _ => bf plus16) := by
  intro i live
  let j : TileIndex [256, 2048] :=
    (⟨i / 2048, by omega⟩, ⟨i % 2048, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have atIndex : address j.1.val j.2.1.val = i := by dsimp [address, j]; omega
  exact (congrArg (t.mem "vmm_5") atIndex).symm.trans (cells j)

attribute [local irreducible] evaluate in
theorem readback_all (M : Algebra Word) (s : State Word) (axes : Axes 256 2048 s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)) :
    MemoryAs (evaluate M 256 2048 s axes).val "vmm_5" 524288 (fun _ => bf plus16) :=
  linear_readback (evaluate M 256 2048 s axes).val
    (readback M 256 2048 s axes (Nat.le_refl _) (Nat.le_refl _) gradient weight)

#axiomsClean zero_dot
#axiomsClean readback
#axiomsClean readback_all
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjectionWords

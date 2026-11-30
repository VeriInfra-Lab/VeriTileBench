import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus64 minus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp read_bf read_fp canonical_fp32_load)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev nan16 := FP.Value.qNaN .bf16

namespace WidenKeyHead

private def code (width : Nat) : ComputeKernel :=
  let vmm_6 : RegionName := "vmm_6"
  let vto_copy_26 : RegionName := "vto_copy_26"
  triton {
    r113_z = tl.arange($(width))
    r113_value = tl.load($(vmm_6) + ((((r113_z / $(256)) % $(128)) * $(256)) + (r113_z % $(256))), dtype=tl.bfloat16)
    r113_value = r113_value.to(tl.float32)
    r113_value = tl.broadcast_to(r113_value, [$(width)])
    tl.store($(vto_copy_26) + r113_z, r113_value)
  }

private theorem source :
    (code 32768).surfaceBody = (Kernels.original.surfaceBody.drop 584).take 5 := rfl

private def evaluate (rest : Algebra Word) (width : Nat) (s : State Word) :
    { t : State Word // run (backend rest) (code width).surfaceBody s = some t } := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem first_word (rest : Algebra Word) (width : Nat) (s : State Word) (live : 0 < width)
    (incoming : s.mem "vmm_6" 0 = bf nan16) :
    (evaluate rest width s).val.mem "vto_copy_26" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at width "vto_copy_26" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
    ofFloat, toFloat, Fin.val_mk, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_add, Nat.add_zero, Nat.zero_sub, canonical_fp32_load]
  rw [incoming, read_bf]
  rfl

attribute [local irreducible] Kernels.original evaluate in
theorem observe (rest : Algebra Word) (s t : State Word)
    (done : run (backend rest) ((Kernels.original.surfaceBody.drop 584).take 5) s = some t)
    (incoming : s.mem "vmm_6" 0 = bf nan16) : t.mem "vto_copy_26" 0 = fp nan32 := by
  have checked : run (backend rest) (code 32768).surfaceBody s = some t := source.symm ▸ done
  have result := (evaluate rest 32768 s).property.symm.trans checked
  exact Option.some.inj result ▸ first_word rest 32768 s (by decide) incoming

#axiomsClean observe
end WidenKeyHead

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceDense

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceDense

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

private theorem add_nan (other : FP.Value .bf16) :
    FP.add .ieeeValue nan16 other = nan16 := by
  unfold FP.add
  cases (FP.prepare .ieeeValue other).decode <;> rfl

namespace SumInputs

private def code (width : Nat) : ComputeKernel :=
  let vadd_15 : RegionName := "vadd_15"
  let vmm_7 : RegionName := "vmm_7"
  let vmm_9 : RegionName := "vmm_9"
  triton {
    r145_z = tl.arange($(width))
    r145_value = (tl.load($(vmm_7) + ((((r145_z / $(512)) % $(128)) * $(512)) + (r145_z % $(512))), dtype=tl.bfloat16) + tl.load($(vmm_9) + ((((r145_z / $(512)) % $(128)) * $(512)) + (r145_z % $(512))), dtype=tl.bfloat16))
    r145_value = r145_value.to(tl.bfloat16)
    r145_value = tl.broadcast_to(r145_value, [$(width)])
    tl.store($(vadd_15) + r145_z, r145_value)
  }

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 755).take 5 := rfl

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
    (incoming : s.mem "vmm_7" 0 = bf nan16) :
    (evaluate rest width s).val.mem "vadd_15" 0 = bf nan16 := by
  simp only [evaluate]
  rw [dense_at width "vadd_15" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
    ofFloat, toFloat, Fin.val_mk, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_add, Nat.add_zero, Nat.zero_sub, canonical_fp32_load]
  rw [incoming, read_bf]
  change bf (FP.add .ieeeValue nan16 _) = bf nan16
  rw [add_nan]

attribute [local irreducible] Kernels.original evaluate in
theorem observe (rest : Algebra Word) (s t : State Word)
    (done : run (backend rest) ((Kernels.original.surfaceBody.drop 755).take 5) s = some t)
    (incoming : s.mem "vmm_7" 0 = bf nan16) : t.mem "vadd_15" 0 = bf nan16 := by
  have checked : run (backend rest) (code 65536).surfaceBody s = some t := source.symm ▸ done
  have result := (evaluate rest 65536 s).property.symm.trans checked
  exact Option.some.inj result ▸ first_word rest 65536 s (by decide) incoming

#axiomsClean observe
end SumInputs

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceDense

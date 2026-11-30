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

namespace HeadPack

private def code (width : Nat) : ComputeKernel :=
  let vbmm_2 : RegionName := "vbmm_2"
  let vbmm_4 : RegionName := "vbmm_4"
  let vcat_8 : RegionName := "vcat_8"
  triton {
    r110_z = tl.arange($(width))
    r110_value = tl.where((r110_z % $(448)) < $(192), tl.load($(vbmm_4) + ((((((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z % $(448)) - $(0)) * $(128)) + ((r110_z / $(448)) % $(128))) / $(32768)) % $(8)) * $(32768)) + ((((((r110_z / $(57344)) % $(8)) * $(256)) + ((r110_z % $(448)) - $(0))) % $(256)) * $(128)) + ((r110_z / $(448)) % $(128))), dtype=tl.bfloat16), tl.load($(vbmm_2) + ((((((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z / $(448)) % $(128)) * $(256)) + ((r110_z % $(448)) - $(192))) / $(32768)) % $(8)) * $(32768)) + (((((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z / $(448)) % $(128)) * $(256)) + ((r110_z % $(448)) - $(192))) / $(256)) % $(128)) * $(256)) + (((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z / $(448)) % $(128)) * $(256)) + ((r110_z % $(448)) - $(192))) % $(256))), dtype=tl.bfloat16))
    r110_value = r110_value.to(tl.bfloat16)
    r110_value = tl.broadcast_to(r110_value, [$(width)])
    tl.store($(vcat_8) + r110_z, r110_value)
  }

private theorem source :
    (code 458752).surfaceBody = (Kernels.original.surfaceBody.drop 566).take 5 := rfl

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
    (incoming : s.mem "vbmm_4" 0 = bf nan16) :
    (evaluate rest width s).val.mem "vcat_8" 0 = bf nan16 := by
  simp only [evaluate]
  rw [dense_at width "vcat_8" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
    ofFloat, toFloat, Fin.val_mk, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_add, Nat.add_zero, Nat.zero_sub, canonical_fp32_load]
  simp only [if_pos (by decide : (0 : Nat) < 192)]
  rw [incoming, read_bf]
  rfl

attribute [local irreducible] Kernels.original evaluate in
theorem observe (rest : Algebra Word) (s t : State Word)
    (done : run (backend rest) ((Kernels.original.surfaceBody.drop 566).take 5) s = some t)
    (incoming : s.mem "vbmm_4" 0 = bf nan16) : t.mem "vcat_8" 0 = bf nan16 := by
  have checked : run (backend rest) (code 458752).surfaceBody s = some t := source.symm ▸ done
  have result := (evaluate rest 458752 s).property.symm.trans checked
  exact Option.some.inj result ▸ first_word rest 458752 s (by decide) incoming

#axiomsClean observe
end HeadPack

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceDense

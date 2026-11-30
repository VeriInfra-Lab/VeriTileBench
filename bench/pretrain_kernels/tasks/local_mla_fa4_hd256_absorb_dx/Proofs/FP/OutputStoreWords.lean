import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStoreTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStoreWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

open OutputStoreTrace
open Arithmetic (withBf16Add bf16_add)

private theorem add_nan (other : FP.Value .bf16) : FP.add .ieeeValue nan other = nan := by
  unfold FP.add
  cases (FP.prepare .ieeeValue other).decode <;> rfl

theorem sum_nan (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (known : s.mem "vmm_7" 0 = bf nan) :
    (evaluateSum (arithmetic (withBf16Add rest)) rows s).val.mem "vadd_15" 0 = bf nan := by
  simp only [evaluateSum]
  rw [dense_at rows "vadd_15" _ _ 0 live]
  have address : 0 / 65536 % 2 * 65536 + 0 / 512 % 128 * 512 + 0 % 512 = 0 := by decide +kernel
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk, address]
  rw [known, read_bf, bf16_add]
  change Cell.mk .bf16 ((arithmetic (withBf16Add rest)).cast none .bf16 .bf16
    (FP.PermutePair.store16 (FP.add .ieeeValue nan ((s.mem "vmm_9" 0).read .bf16).bf))) = _
  rw [add_nan]
  rfl

theorem sum_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (left : s.mem "vmm_7" 0 = bf plus16) (right : s.mem "vmm_9" 0 = bf plus16) :
    (evaluateSum (arithmetic (withBf16Add rest)) rows s).val.mem "vadd_15" 0 = bf plus16 := by
  simp only [evaluateSum]
  rw [dense_at rows "vadd_15" _ _ 0 live]
  have address : 0 / 65536 % 2 * 65536 + 0 / 512 % 128 * 512 + 0 % 512 = 0 := by decide +kernel
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk, address]
  rw [left, right, read_bf, bf16_add]
  change Cell.mk .bf16 ((arithmetic (withBf16Add rest)).cast none .bf16 .bf16
    (FP.PermutePair.store16 (FP.add .ieeeValue plus16 plus16))) = _
  rw [show FP.add .ieeeValue plus16 plus16 = plus16 by decide +kernel]
  rfl

theorem store_word (M : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (word : FP.Value .bf16) (known : s.mem "vadd_15" 0 = bf word) :
    (evaluateStore M rows s).val.mem "out" 0 = bf word := by
  simp only [evaluateStore]
  rw [dense_at rows "out" _ _ 0 live]
  have address : 0 / 65536 % 2 * 65536 + 0 / 512 % 128 * 512 + 0 % 512 = 0 := by decide +kernel
  simp only [Fin.val_mk, address]
  rw [known, read_bf]
  rfl

#axiomsClean sum_nan
#axiomsClean sum_zero
#axiomsClean store_word
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStoreWords

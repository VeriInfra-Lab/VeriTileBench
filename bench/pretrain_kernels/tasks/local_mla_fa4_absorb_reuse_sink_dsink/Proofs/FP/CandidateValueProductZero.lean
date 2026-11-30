import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueWords
import Mathlib.Tactic.IntervalCases

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueProductZero

open VeriTile Triton
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open CandidateValueWords (value)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev productWithZero (row : Fin 128) : Prop :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (value row)) (FP.cast .fp32 .ieeeValue plus16) = zero32

private theorem chunk0 (i : Fin 16) : productWithZero ⟨i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk0

private theorem chunk1 (i : Fin 16) : productWithZero ⟨16 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨16 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk1

private theorem chunk2 (i : Fin 16) : productWithZero ⟨32 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨32 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk2

private theorem chunk3 (i : Fin 16) : productWithZero ⟨48 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨48 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk3

private theorem chunk4 (i : Fin 16) : productWithZero ⟨64 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨64 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk4

private theorem chunk5 (i : Fin 16) : productWithZero ⟨80 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨80 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk5

private theorem chunk6 (i : Fin 16) : productWithZero ⟨96 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨96 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk6

private theorem chunk7 (i : Fin 16) : productWithZero ⟨112 + i.val, by omega⟩ := by
  have checked : ∀ i : Fin 16, productWithZero ⟨112 + i.val, by omega⟩ := by decide +kernel
  exact checked i

#axiomsClean chunk7

theorem zero_product (row : Fin 128) : productWithZero row := by
  let i : Fin 16 := ⟨row.val % 16, Nat.mod_lt _ (by decide)⟩
  have block : row.val / 16 < 8 := by omega
  interval_cases index : row.val / 16
  · exact (show (⟨i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk0 i
  · exact (show (⟨16 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk1 i
  · exact (show (⟨32 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk2 i
  · exact (show (⟨48 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk3 i
  · exact (show (⟨64 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk4 i
  · exact (show (⟨80 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk5 i
  · exact (show (⟨96 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk6 i
  · exact (show (⟨112 + i.val, by omega⟩ : Fin 128) = row from Fin.ext (by dsimp [i]; omega)) ▸ chunk7 i

#axiomsClean zero_product

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueProductZero

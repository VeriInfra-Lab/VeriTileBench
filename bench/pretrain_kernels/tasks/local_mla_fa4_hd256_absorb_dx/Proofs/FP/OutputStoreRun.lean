import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStoreWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStoreRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open Arithmetic (withBf16Add)
open OutputStoreTrace OutputStoreWords

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 3000000

abbrev body := (sumCode size).surfaceBody ++ (storeCode size).surfaceBody

attribute [local irreducible] evaluateSum evaluateStore in
theorem from_nan (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (lfit : size ≤ b "vmm_7") (rfit : size ≤ b "vmm_9") (middle : size ≤ b "vadd_15") (last : size ≤ b "out")
    (left : s.mem "vmm_7" 0 = bf nan) :
    ∃ t, Trace (arithmetic (withBf16Add rest)) b body s t ∧ t.mem "out" 0 = bf nan := by
  let machine := arithmetic (withBf16Add rest)
  let t := part machine b s lfit rfit middle last
  exact ⟨t.val, t.property, store_word machine size _ (by decide) nan (sum_nan rest size s (by decide) left)⟩

attribute [local irreducible] evaluateSum evaluateStore in
theorem from_zero (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (lfit : size ≤ b "vmm_7") (rfit : size ≤ b "vmm_9") (middle : size ≤ b "vadd_15") (last : size ≤ b "out")
    (left : s.mem "vmm_7" 0 = bf plus16) (right : s.mem "vmm_9" 0 = bf plus16) :
    ∃ t, Trace (arithmetic (withBf16Add rest)) b body s t ∧ t.mem "out" 0 = bf plus16 := by
  let machine := arithmetic (withBf16Add rest)
  let t := part machine b s lfit rfit middle last
  exact ⟨t.val, t.property, store_word machine size _ (by decide) plus16 (sum_zero rest size s (by decide) left right)⟩

#axiomsClean from_nan
#axiomsClean from_zero
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStoreRun

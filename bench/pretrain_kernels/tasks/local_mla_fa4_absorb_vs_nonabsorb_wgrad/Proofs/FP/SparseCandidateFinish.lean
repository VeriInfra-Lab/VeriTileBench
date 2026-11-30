import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateFirstKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateValueCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateWeightDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateWeightPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseFinalStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateFinish

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
attribute [local irreducible] Kernels.candidate

private abbrev body := Kernels.candidate.surfaceBody
private abbrev slice (i n : Nat) := (body.drop i).take n
private abbrev limits := BufferBounds.bounds

private theorem adjacent (i a b : Nat) :
    slice i a ++ slice (i + a) b = slice i (a + b) := by
  simp only [slice, List.take_add, List.drop_drop]

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

theorem execute (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttention.Ready s) :
    ∃ t, Trace (backend rest) limits (body.drop 426) s t ∧
      t.mem "out" 65536 = bf (FP.Value.ofBits .bf16 0x4001) := by
  let M := backend rest
  obtain ⟨a, first, k1, v1wide⟩ := SparseCandidateFirstKeyValue.early rest s input
  obtain ⟨b, narrow, v1⟩ := SparseCandidateValueCast.execute rest a v1wide
  have front := first.concat narrow
  have secondInput : SparseCandidateAttention.Ready b :=
    ⟨retain front (by decide +kernel) input.query, retain front (by decide +kernel) input.key,
     retain front (by decide +kernel) input.upstream, retain front (by decide +kernel) input.values,
     retain front (by decide +kernel) input.joinedValues, retain front (by decide +kernel) input.normalizers,
     retain front (by decide +kernel) input.latent⟩
  obtain ⟨c, second, k2, v2⟩ := SparseCandidateSecond.execute rest b secondInput
  obtain ⟨d, joinK, _⟩ := SparseCandidateJoin.execute rest .key c
    (retain (narrow.concat second) (by decide +kernel) k1) k2
  obtain ⟨e, joinV, v⟩ := SparseCandidateJoin.execute rest .value d
    (retain (second.concat joinK) (by decide +kernel) v1)
    (retain joinK (by decide +kernel) v2)
  have after := second.concat (joinK.concat joinV)
  have coeff := retain after (by decide +kernel) secondInput.latent
  obtain ⟨f, dotK, _⟩ := SparseCandidateWeightDot.execute rest .key e v coeff
  obtain ⟨g, dotV, val⟩ := SparseCandidateWeightDot.execute rest .value f
    (retain dotK (by decide +kernel) v) (retain dotK (by decide +kernel) coeff)
  obtain ⟨h, pack, packed⟩ := SparseCandidateWeightPack.execute rest g _ (val rfl)
  obtain ⟨t, store, observed⟩ := SparseFinalStore.candidate M h _ packed
  have layout :
      slice 426 104 ++ (slice 530 5 ++ (slice 535 109 ++ (slice 644 5 ++
       (slice 649 5 ++ (slice 654 4 ++ (slice 658 4 ++ (slice 662 5 ++ slice 667 4))))))) =
      body.drop 426 := by
    rw [adjacent 662 5 4, adjacent 658 4 9, adjacent 654 4 13, adjacent 649 5 17,
      adjacent 644 5 22, adjacent 535 109 27, adjacent 530 5 136, adjacent 426 104 141]
    change (body.drop 426).take 245 = body.drop 426
    exact List.take_of_length_le (by decide +kernel)
  exact ⟨t, pin (first.concat (narrow.concat (second.concat (joinK.concat (joinV.concat
    (dotK.concat (dotV.concat (pack.concat store)))))))) layout, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateFinish

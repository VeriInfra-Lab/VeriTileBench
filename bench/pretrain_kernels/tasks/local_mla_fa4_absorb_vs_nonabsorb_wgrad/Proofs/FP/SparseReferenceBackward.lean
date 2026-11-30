import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceScoreDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceProbabilityAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceKeyDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterValueLater
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.NarrowKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterValueEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.AddValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.NarrowKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.AddKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf fp witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open SparseReferenceValueDots (Half)
open SparseReferencePlacement

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 8500000
attribute [local irreducible] Kernels.original

abbrev arithmetic (rest : Algebra Word) := witnessRest (withKeyWidth rest)
abbrev backend (rest : Algebra Word) := model (withBf16Add (arithmetic rest))
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (i n : Nat) := (body.drop i).take n
private abbrev limits := BufferBounds.bounds

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

private theorem adjacent (i a b : Nat) :
    slice i a ++ slice (i + a) b = slice i (a + b) := by
  simp only [slice, List.take_add, List.drop_drop]

private abbrev Grad (s : State Word) :=
  MemoryAs s "vmm_4" 262144 (fun i => bf (SparseGradientProjection.projectedGradient i))

private abbrev BF16Zero (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => bf plus16)

private abbrev FP32Zero (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => fp zero32)

private theorem pass (rest : Algebra Word) (half : Half) (s : State Word)
    (weights : MemoryAs s (SparseReferenceValueAdjoint.weights half) 131072
      (fun i => bf (local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.word i)))
    (probability : MemoryAs s (SparseReferenceProbabilityAdjoint.probabilities half) 131072
      SparseStableSoftmax.probabilityWord)
    (query : SparseReferenceLogits.WideQuery s (SparseReferenceKeyDots.query half))
    (dy : Grad s) (v : BF16Zero s "vbmm_1" 262144) :
    ∃ t, Trace (backend rest) limits (slice (SparseReferenceValueAdjoint.first half) 37) s t ∧
      MemoryAs t (SparseReferenceValueAdjoint.output half) 131072
        (fun i => bf (SparseReferenceValueDots.result half i)) ∧
      FP32Zero t (SparseReferenceKeyDots.output half) 196608 := by
  let M := withBf16Add (arithmetic rest)
  obtain ⟨a, dv, dvWords⟩ := SparseReferenceValueAdjoint.execute M half s weights dy
  obtain ⟨b, dp, dpWords⟩ := SparseReferenceScoreDots.execute M half a
    (retain dv (by cases half <;> decide +kernel) dy) (retain dv (by cases half <;> decide +kernel) v)
  have first := dv.concat dp
  have dProb : BF16Zero b (SparseReferenceProbabilityAdjoint.firstInput half) 131072 := by
    cases half <;> exact dpWords
  have p := retain first (by cases half <;> decide +kernel) probability
  obtain ⟨c, ds, dsWords⟩ := SparseReferenceProbabilityAdjoint.forward (withBf16Add rest) half b dProb p
  have through := first.concat ds
  have delta : FP32Zero c (SparseReferenceKeyDots.delta half) 131072 := by
    cases half <;> exact dsWords
  obtain ⟨t, dk, dkWords⟩ := SparseReferenceKeyDots.execute M half c
    (retain through (by cases half <;> decide +kernel) query) delta
  have tail := dp.concat (ds.concat dk)
  have layout :
      slice (SparseReferenceValueAdjoint.first half) 4 ++
       (slice (SparseReferenceScoreDots.start half) 4 ++
        (slice (SparseReferenceProbabilityAdjoint.first half) 25 ++
         slice (SparseReferenceKeyDots.start half) 4)) =
       slice (SparseReferenceValueAdjoint.first half) 37 := by
    cases half
    · change slice 386 4 ++ (slice 390 4 ++ (slice 394 25 ++ slice 419 4)) = slice 386 37
      rw [adjacent 394 25 4, adjacent 390 4 29, adjacent 386 4 33]
    · change slice 438 4 ++ (slice 442 4 ++ (slice 446 25 ++ slice 471 4)) = slice 438 37
      rw [adjacent 446 25 4, adjacent 442 4 29, adjacent 438 4 33]
  exact ⟨t, pin (dv.concat tail) layout, retain tail (by cases half <;> decide +kernel) dvWords, dkWords⟩

private theorem placeLater (rest : Algebra Word) (s : State Word)
    (v : BF16Zero s "vbmm_6" 131072) (k : FP32Zero s "vbmm_8" 196608) :
    ∃ t, Trace (backend rest) limits (slice 423 15) s t ∧
      BF16Zero t "vslice_backward" 262144 ∧ BF16Zero t "vslice_backward_1" 393216 := by
  let M := withBf16Add (arithmetic rest)
  obtain ⟨a, scatterValues, values⟩ := ScatterValueLater.execute M s v
  obtain ⟨b, castKey, keys⟩ := NarrowKeyLater.execute M a (retain scatterValues (by decide +kernel) k)
  obtain ⟨t, scatterKeys, found⟩ := ScatterKeyLater.execute M b keys
  have tail := castKey.concat scatterKeys
  have layout : slice 423 5 ++ (slice 428 5 ++ slice 433 5) = slice 423 15 := by
    rw [adjacent 428 5 5, adjacent 423 5 10]
  exact ⟨t, pin (scatterValues.concat tail) layout, retain tail (by decide +kernel) values, found⟩

structure Weights (s : State Word) : Prop where
  values : MemoryAs s "vadd_8" 262144 (fun i => bf (ScatterValueEarlier.scattered i))
  keys : BF16Zero s "vadd_9" 393216
  latent : MemoryAs s "vto_copy_20" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

private theorem placeEarlier (rest : Algebra Word) (s : State Word)
    (v : MemoryAs s "vbmm_9" 131072 (fun i => bf (SparseReferenceValueDots.result .earlier i)))
    (k : FP32Zero s "vbmm_11" 196608) (oldV : BF16Zero s "vslice_backward" 262144)
    (oldK : BF16Zero s "vslice_backward_1" 393216) :
    ∃ t, Trace (backend rest) limits (slice 475 25) s t ∧
      MemoryAs t "vadd_8" 262144 (fun i => bf (ScatterValueEarlier.scattered i)) ∧
      BF16Zero t "vadd_9" 393216 := by
  let base := arithmetic rest
  let M := withBf16Add base
  obtain ⟨a, scatterV, earlyV⟩ := ScatterValueEarlier.execute M s v
  obtain ⟨b, addV, joinedV⟩ := AddValue.execute base a (retain scatterV (by decide +kernel) oldV) earlyV
  have throughV := scatterV.concat addV
  obtain ⟨c, nk, narrow⟩ := NarrowKeyEarlier.execute M b (retain throughV (by decide +kernel) k)
  obtain ⟨d, sk, earlyK⟩ := ScatterKeyEarlier.execute M c narrow
  have before := throughV.concat (nk.concat sk)
  obtain ⟨t, addK, joinedK⟩ := AddKey.execute base d (retain before (by decide +kernel) oldK) earlyK
  have tail := nk.concat (sk.concat addK)
  have layout : slice 475 5 ++ (slice 480 5 ++ (slice 485 5 ++ (slice 490 5 ++ slice 495 5))) =
      slice 475 25 := by
    rw [adjacent 490 5 5, adjacent 485 5 10, adjacent 480 5 15, adjacent 475 5 20]
  exact ⟨t, pin (scatterV.concat (addV.concat tail)) layout,
    retain tail (by decide +kernel) joinedV, joinedK⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : SparseReferenceAttention.Ready s) :
    ∃ t, Trace (backend rest) limits (slice 386 114) s t ∧ Weights t := by
  obtain ⟨a, later, lateV, lateK⟩ := pass rest .later s input.secondWeight input.secondProb
    input.secondQuery input.upstream input.values
  obtain ⟨b, placed, storedV, storedK⟩ := placeLater rest a lateV lateK
  have before := later.concat placed
  obtain ⟨c, earlier, earlyV, earlyK⟩ := pass rest .earlier b
    (retain before (by decide +kernel) input.firstWeight)
    (retain before (by decide +kernel) input.firstProb)
    (retain before (by decide +kernel) input.firstQuery)
    (retain before (by decide +kernel) input.upstream) (retain before (by decide +kernel) input.values)
  obtain ⟨t, joined, values, keys⟩ := placeEarlier rest c earlyV earlyK
    (retain earlier (by decide +kernel) storedV) (retain earlier (by decide +kernel) storedK)
  have walked := later.concat (placed.concat (earlier.concat joined))
  have layout : slice 386 37 ++ (slice 423 15 ++ (slice 438 37 ++ slice 475 25)) =
      slice 386 114 := by
    rw [adjacent 438 37 25, adjacent 423 15 62, adjacent 386 37 77]
  exact ⟨t, pin walked layout, ⟨values, keys, retain walked (by decide +kernel) input.latent⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceBackward

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceValueAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceBothAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceQueryCast518

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceJoined

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 8500000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds
abbrev machine (rest : Algebra Word) := SparseQueryComputation.backend (withBf16Add rest)

structure Ready (s : State Word) : Prop where
  value : MemoryAs s "vadd_8" 262144 (fun i => bf (SparseReferenceValueScatter.scattered i))
  key : MemoryAs s "vadd_9" 393216 (fun _ => bf plus16)
  query : MemoryAs s "vadd_10" 393216 (fun _ => bf plus16)

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (machine rest) limits (body.take 533) s t ∧ Ready t := by
  let base := witnessRest (withKeyWidth rest)
  let M := withBf16Add base
  obtain ⟨s493, p493, old⟩ := SparseReferenceBothAdjoints.original (withBf16Add rest) s input dy
  obtain ⟨s498, run493, o493⟩ := SparseReferenceValueScatter.execute M s493
    old.earlierValue
  have p498 := concatenate_prefix (body := body) (offset := 493) (count := 5) p493 run493
  obtain ⟨s503, run498, o498⟩ := SparseReferenceValueAdd.execute base s498
    (SparsePrefixReadback.carry (body := body) (start := 493) (count := 5) p493 p498 _ (by decide +kernel) old.laterValue)
    o493
  have p503 := concatenate_prefix (body := body) (offset := 498) (count := 5) p498 run498
  obtain ⟨s508, run503, o503⟩ := SparseReferencePlacements.At503.execute M s503
    (SparsePrefixReadback.carry (body := body) (start := 493) (count := 10) p493 p503 _ (by decide +kernel) old.earlierKey)
  have p508 := concatenate_prefix (body := body) (offset := 503) (count := 5) p503 run503
  obtain ⟨s513, run508, o508⟩ := SparseReferencePlacements.At508.execute M s508
    o503
  have p513 := concatenate_prefix (body := body) (offset := 508) (count := 5) p508 run508
  obtain ⟨s518, run513, o513⟩ := SparseReferencePlacements.At513.execute base s513
    (SparsePrefixReadback.carry (body := body) (start := 493) (count := 20) p493 p513 _ (by decide +kernel) old.laterKey)
    o508
  have p518 := concatenate_prefix (body := body) (offset := 513) (count := 5) p513 run513
  obtain ⟨s523, run518, o518⟩ := SparseReferenceQueryCast518.execute M s518
    (SparsePrefixReadback.carry (body := body) (start := 493) (count := 25) p493 p518 _ (by decide +kernel) old.earlierQuery)
  have p523 := concatenate_prefix (body := body) (offset := 518) (count := 5) p518 run518
  obtain ⟨s528, run523, o523⟩ := SparseReferencePlacements.At523.execute M s523
    o518
  have p528 := concatenate_prefix (body := body) (offset := 523) (count := 5) p523 run523
  obtain ⟨s533, run528, o528⟩ := SparseReferencePlacements.At528.execute base s528
    (SparsePrefixReadback.carry (body := body) (start := 493) (count := 35) p493 p528 _ (by decide +kernel) old.laterQuery)
    o523
  have p533 := concatenate_prefix (body := body) (offset := 528) (count := 5) p528 run528
  exact ⟨s533, p533, ⟨(SparsePrefixReadback.carry (body := body) (start := 503) (count := 30) p503 p533 _ (by decide +kernel) o498),
    (SparsePrefixReadback.carry (body := body) (start := 518) (count := 15) p518 p533 _ (by decide +kernel) o513), o528⟩⟩

#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceJoined

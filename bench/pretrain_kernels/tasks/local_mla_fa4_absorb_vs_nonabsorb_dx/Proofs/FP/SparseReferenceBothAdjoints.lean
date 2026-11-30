import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparsePrefixReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferencePlacements
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceQueryCast442
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceQueryAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceBothAdjoints

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open SparseQueryComputation (backend)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7500000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds

structure Ready (s : State Word) : Prop where
  laterValue : MemoryAs s "vslice_backward" 262144 (fun _ => bf plus16)
  laterKey : MemoryAs s "vslice_backward_1" 393216 (fun _ => bf plus16)
  laterQuery : MemoryAs s "vslice_backward_2" 393216 (fun _ => bf plus16)
  earlierValue : MemoryAs s "vbmm_10" 131072 (fun i => bf (SparseOverflowReferenceDots.result .earlier i))
  earlierKey : MemoryAs s "vbmm_12" 196608 (fun _ => fp zero32)
  earlierQuery : MemoryAs s "vbmm_13" 196608 (fun _ => fp zero32)

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) limits (body.take 493) s t ∧ Ready t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨s427, p427, old⟩ := SparseReferenceQueryAdjoint.original rest s input dy
  have first := old.first
  obtain ⟨s432, run427, out427⟩ := SparseReferencePlacements.At427.execute M s427
    first.value
  have p432 := concatenate_prefix (body := body) (offset := 427) (count := 5) p427 run427
  obtain ⟨s437, run432, out432⟩ := SparseReferencePlacements.At432.execute M s432
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 5) p427 p432 _ (by decide +kernel) first.key)
  have p437 := concatenate_prefix (body := body) (offset := 432) (count := 5) p432 run432
  obtain ⟨s442, run437, out437⟩ := SparseReferencePlacements.At437.execute M s437
    out432
  have p442 := concatenate_prefix (body := body) (offset := 437) (count := 5) p437 run437
  obtain ⟨s447, run442, out442⟩ := SparseReferenceQueryCast442.execute M s442
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 15) p427 p442 _ (by decide +kernel) old.dQuery)
  have p447 := concatenate_prefix (body := body) (offset := 442) (count := 5) p442 run442
  obtain ⟨s452, run447, out447⟩ := SparseReferencePlacements.At447.execute M s447
    out442
  have p452 := concatenate_prefix (body := body) (offset := 447) (count := 5) p447 run447
  obtain ⟨s456, run452, out452⟩ := SparseOverflowReferenceDots.execute M .earlier s452
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 25) p427 p452 _ (by decide +kernel) first.attention.firstWeight)
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 25) p427 p452 _ (by decide +kernel) first.attention.gradient)
  have p456 := concatenate_prefix (body := body) (offset := 452) (count := 4) p452 run452
  obtain ⟨s460, run456, out456⟩ := SparseOverflowReferenceScores.execute M .earlier s456
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 29) p427 p456 _ (by decide +kernel) first.attention.gradient)
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 29) p427 p456 _ (by decide +kernel) first.attention.values)
  have p460 := concatenate_prefix (body := body) (offset := 456) (count := 4) p456 run456
  obtain ⟨s489, run460, out460, dk⟩ := SparseReferenceDerivatives.execute rest .earlier s460
    out456
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 33) p427 p460 _ (by decide +kernel) first.attention.firstProb)
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 33) p427 p460 _ (by decide +kernel) first.attention.firstQuery)
  have p489 := concatenate_prefix (body := body) (offset := 460) (count := 29) p460 run460
  obtain ⟨s493, run489, out489⟩ := SparseReferenceQueryAdjoint.execute rest .earlier s489
    out460
    (SparsePrefixReadback.carry (body := body) (start := 427) (count := 62) p427 p489 _ (by decide +kernel) old.earlierKey)
  have p493 := concatenate_prefix (body := body) (offset := 489) (count := 4) p489 run489
  exact ⟨s493, p493, ⟨
    (SparsePrefixReadback.carry (body := body) (start := 432) (count := 61) p432 p493 _ (by decide +kernel) out427),
    (SparsePrefixReadback.carry (body := body) (start := 442) (count := 51) p442 p493 _ (by decide +kernel) out437),
    (SparsePrefixReadback.carry (body := body) (start := 452) (count := 41) p452 p493 _ (by decide +kernel) out447),
    (SparsePrefixReadback.carry (body := body) (start := 456) (count := 37) p456 p493 _ (by decide +kernel) out452),
    (SparsePrefixReadback.carry (body := body) (start := 489) (count := 4) p489 p493 _ (by decide +kernel) dk),
    out489⟩⟩

#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceBothAdjoints

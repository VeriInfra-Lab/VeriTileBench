import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceSelect
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceRotarySource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceHeadGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open SparseCandidateHeadProjection (machine)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 9000000
attribute [local irreducible] relabel

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev base (rest : Algebra Word) :=
  local_mla_fa4_absorb_dx.CandidateScores.argument (withBf16Negate rest)

structure Ready (s : State Word) : Prop where
  heads : MemoryAs s "vselect_backward" 131072 (fun _ => bf plus16)
  key : MemoryAs s "vadd_16" 16384 (fun _ => bf plus16)
  query : MemoryAs s "vcat_5" 393216 (fun _ => bf plus16)

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (machine rest) limits (body.take 662) s t ∧ Ready t := by
  let arg := withBf16Add (base rest)
  let M := witnessRest (withKeyWidth arg)
  obtain ⟨a, early, prepared⟩ := SparseReferenceStart.execute arg s input
  have coeff : SparseReferenceHeadWords.Coefficients a := by
    have found := target_memory (names := SparseReferenceStart.names) (target := "vto_copy_5")
      (by decide +kernel) prepared.keyHeads
    rwa [relabel_inverse] at found
  obtain ⟨s533, joinedTrace, joined⟩ := SparseReferenceJoined.original (base rest) s input dy
  have p533 : Trace (machine rest) limits (body.take 533) s s533 := joinedTrace
  have c533 := SparsePrefixReadback.carry (body := body) (start := 256) (count := 277) early joinedTrace
    _ (by decide +kernel) coeff
  obtain ⟨s539, r533, w533⟩ := SparseReferenceRotarySource.At533.execute rest s533
    joined.key
  have p539 := concatenate_prefix (body := body) (offset := 533) (count := 6) p533 r533
  obtain ⟨s543, r539, w539⟩ := SparseReferenceHeadWords.execute M .value s539
    (SparsePrefixReadback.carry (body := body) (start := 533) (count := 6) p533 p539 _ (by decide +kernel) joined.value)
    (SparsePrefixReadback.carry (body := body) (start := 533) (count := 6) p533 p539 _ (by decide +kernel) c533)
  have p543 := concatenate_prefix (body := body) (offset := 539) (count := 4) p539 r539
  obtain ⟨s547, r543, w543⟩ := SparseReferenceHeadWords.execute M .key s543
    (SparsePrefixReadback.carry (body := body) (start := 533) (count := 10) p533 p543 _ (by decide +kernel) joined.key)
    (SparsePrefixReadback.carry (body := body) (start := 533) (count := 10) p533 p543 _ (by decide +kernel) c533)
  have p547 := concatenate_prefix (body := body) (offset := 543) (count := 4) p543 r543
  obtain ⟨s552, r547, w547⟩ := SparseReferenceRotarySource.At547.execute rest s547
    (SparsePrefixReadback.carry (body := body) (start := 543) (count := 4) p543 p547 _ (by decide +kernel) w539)
    w543
  have p552 := concatenate_prefix (body := body) (offset := 547) (count := 5) p547 r547
  obtain ⟨s557, r552, w552⟩ := SparseReferenceSelect.execute M s552
    w547
  have p557 := concatenate_prefix (body := body) (offset := 552) (count := 5) p552 r552
  obtain ⟨s662, r557, w557, query⟩ := SparseReferenceRotarySource.At557.execute rest s557
    (SparsePrefixReadback.carry (body := body) (start := 539) (count := 18) p539 p557 _ (by decide +kernel) w533)
    (SparsePrefixReadback.carry (body := body) (start := 533) (count := 24) p533 p557 _ (by decide +kernel) joined.query)
  have p662 := concatenate_prefix (body := body) (offset := 557) (count := 105) p557 r557
  exact ⟨s662, p662, ⟨(SparsePrefixReadback.carry (body := body) (start := 557) (count := 105) p557 p662 _ (by decide +kernel) w552), w557, query⟩⟩

#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceHeadGradient

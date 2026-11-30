import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingAbstractBlock14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingAbstractBlock18
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingAbstractBlock22
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.PrefixPeriod
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside PrefixExecution prefixOriginal prefixCandidate
  selected coefficient_reads originalPrefixWrites candidatePrefixWrites)
open VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb (Kernels.original Kernels.candidate)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 25000000

def pairModel (rest : Algebra Word) : Algebra Word :=
  model (selected (withBf16Sums rest))

theorem selected_sum (rest : Algebra Word) :
    selected (withBf16Sums rest)=withBf16Sums (selected rest) := rfl

def oldWrites :=
  originalPrefixWrites ++ originalWrites14 ++ originalWrites18 ++ originalWrites22

def newWrites :=
  candidatePrefixWrites ++ candidateWrites14 ++ candidateWrites18 ++ candidateWrites22

structure EmbeddingExecution (rest : Algebra Word) (b : RegionName→Nat) (s x y : State Word) : Prop where
  originalTrace : Trace (pairModel rest) b
    VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb.Kernels.original.surfaceBody s x
  candidateTrace : Trace (pairModel rest) b
    VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb.Kernels.candidate.surfaceBody s y
  same : ∀ i, i<2048 → x.mem "out" i=y.mem "out" i
  originalFrame : ∀ r i, FrameOutside oldWrites r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside newWrites r i → y.mem r i=s.mem r i

theorem execute (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (capacity : Caps b) :
    ∃ x y, EmbeddingExecution rest b s x y := by
  let base := withBf16Sums rest
  have fit := prefix_bounds b capacity
  obtain ⟨x0,y0,start⟩ := Prefix.execute_prefix base b s fit
  obtain ⟨oldPeriodic,newPeriodic⟩ := Prefix.prefix_period base b s x0 y0 fit start
  obtain ⟨oldFrame,newFrame⟩ := Prefix.prefix_frames base b s x0 y0 fit start
  have equalInput : ∀ i, i<196608 → x0.mem "input0" i=y0.mem "input0" i := by
    intro i _
    rw [start.originalFrame "input0" i (by decide),start.candidateFrame "input0" i (by decide)]
  have cos := coefficient_reads "vto_copy_5" "candidate_vto_copy_1" x0 y0 start.cos oldPeriodic
  have sin := coefficient_reads "vto_copy_6" "candidate_vto_copy_2" x0 y0 start.sin newPeriodic
  obtain ⟨x1,y1,first⟩ := execute_block14 (selected rest) b capacity x0 y0 equalInput cos sin
  obtain ⟨x2,y2,middle⟩ := execute_block18 (selected rest) b capacity x1 y1
    first.pair14 first.pair15 first.pair16 first.pair17 first.cos first.sin
  obtain ⟨x,y,last⟩ := execute_block22 (selected rest) b capacity x2 y2 middle.pair19 middle.pair21
  have oldHead : Trace (model (withBf16Sums (selected rest))) b prefixOriginal s x0 := by
    rw [←selected_sum]
    exact start.originalTrace
  have newHead : Trace (model (withBf16Sums (selected rest))) b prefixCandidate s y0 := by
    rw [←selected_sum]
    exact start.candidateTrace
  refine ⟨x,y,?_,?_,last.same,?_,?_⟩
  · rw [original_source]
    have total := oldHead.concat (first.originalTrace.concat (middle.originalTrace.concat last.originalTrace))
    simpa only [pairModel,selected_sum,originalBlock14,originalBlock18,originalBlock22,List.append_assoc] using total
  · rw [candidate_source]
    have total := newHead.concat (first.candidateTrace.concat (middle.candidateTrace.concat last.candidateTrace))
    simpa only [pairModel,selected_sum,candidateBlock14,candidateBlock18,candidateBlock22,List.append_assoc] using total
  · intro r i outside
    rw [last.originalFrame r i outside.right,middle.originalFrame r i outside.left.right,
      first.originalFrame r i outside.left.left.right,oldFrame r i outside.left.left.left]
  · intro r i outside
    rw [last.candidateFrame r i outside.right,middle.candidateFrame r i outside.left.right,
      first.candidateFrame r i outside.left.left.right,newFrame r i outside.left.left.left]

#axiomsClean selected_sum
#axiomsClean execute
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

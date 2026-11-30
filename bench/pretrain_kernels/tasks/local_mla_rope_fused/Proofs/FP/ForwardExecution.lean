import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardAbstractBlock14
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardAbstractBlock18
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardAbstractBlock21
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardAbstractBlock29
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.PrefixPeriod
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside PrefixExecution prefixOriginal prefixCandidate
  selected coefficient_reads originalPrefixWrites candidatePrefixWrites)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 23000000

def pairModel (rest : Algebra Word) : Algebra Word :=
  model (selected rest)

def oldWrites :=
  originalPrefixWrites ++ originalWrites14 ++ originalWrites18 ++ originalWrites21 ++ originalWrites29

def newWrites :=
  candidatePrefixWrites ++ candidateWrites14 ++ candidateWrites18 ++ candidateWrites21 ++ candidateWrites29

structure ForwardExecution (rest : Algebra Word) (b : RegionName→Nat) (s x y : State Word) : Prop where
  originalTrace : Trace (pairModel rest) b
    VeriTile.Bench.PretrainKernels.local_mla_rope_fused.Kernels.original.surfaceBody s x
  candidateTrace : Trace (pairModel rest) b
    VeriTile.Bench.PretrainKernels.local_mla_rope_fused.Kernels.candidate.surfaceBody s y
  same : ∀ i, i<196608 → x.mem "out" i=y.mem "out" i
  originalFrame : ∀ r i, FrameOutside oldWrites r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside newWrites r i → y.mem r i=s.mem r i

theorem execute (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (capacity : Caps b) :
    ∃ x y, ForwardExecution rest b s x y := by
  have fit := prefix_bounds b capacity
  obtain ⟨x0,y0,start⟩ := Prefix.execute_prefix rest b s fit
  obtain ⟨cosPeriodic,sinPeriodic⟩ := Prefix.prefix_period rest b s x0 y0 fit start
  obtain ⟨oldFrame,newFrame⟩ := Prefix.prefix_frames rest b s x0 y0 fit start
  have sameInput (r : RegionName) (n : Nat) (oldKeep : r∉Prefix.originalWrites)
      (newKeep : r∉Prefix.candidateWrites) : SameInput r n x0 y0 := by
    intro i _
    rw [start.originalFrame r i oldKeep,start.candidateFrame r i newKeep]
  have cos := coefficient_reads "vto_copy_5" "candidate_vto_copy_1" x0 y0 start.cos cosPeriodic
  have sin := coefficient_reads "vto_copy_6" "candidate_vto_copy_2" x0 y0 start.sin sinPeriodic
  obtain ⟨x1,y1,a⟩ := execute_block14 (selected rest) b capacity x0 y0
    (sameInput "input0" 73728 (by decide) (by decide))
    (sameInput "input2" 2048 (by decide) (by decide))
    (sameInput "input1" 98304 (by decide) (by decide)) cos sin
  obtain ⟨x2,y2,q⟩ := execute_block18 (selected rest) b capacity x1 y1
    a.pair16 a.pair17 a.qInput a.kInput a.keyResidual a.cos a.sin
  obtain ⟨x3,y3,k⟩ := execute_block21 (selected rest) b capacity x2 y2
    q.pair20 q.qInput q.kInput q.keyResidual q.cos q.sin
  obtain ⟨x,y,last⟩ := execute_block29 (selected rest) b capacity x3 y3
    k.pair27 k.pair28 k.keyResidual
  refine ⟨x,y,?_,?_,last.same,?_,?_⟩
  · rw [original_source]
    have total := start.originalTrace.concat
      (a.originalTrace.concat (q.originalTrace.concat (k.originalTrace.concat last.originalTrace)))
    simpa only [pairModel,originalBlock14,originalBlock18,originalBlock21,originalBlock29,List.append_assoc] using total
  · rw [candidate_source]
    have total := start.candidateTrace.concat
      (a.candidateTrace.concat (q.candidateTrace.concat (k.candidateTrace.concat last.candidateTrace)))
    simpa only [pairModel,candidateBlock14,candidateBlock18,candidateBlock21,candidateBlock29,List.append_assoc] using total
  · intro r i outside
    rw [last.originalFrame r i outside.right,k.originalFrame r i outside.left.right,
      q.originalFrame r i outside.left.left.right,a.originalFrame r i outside.left.left.left.right,
      oldFrame r i outside.left.left.left.left]
  · intro r i outside
    rw [last.candidateFrame r i outside.right,k.candidateFrame r i outside.left.right,
      q.candidateFrame r i outside.left.left.right,a.candidateFrame r i outside.left.left.left.right,
      newFrame r i outside.left.left.left.left]

#axiomsClean execute
end
end VeriTile.Triton.FP.MLARotary.Forward

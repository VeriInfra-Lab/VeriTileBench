import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep22
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep23
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep24
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep25
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12500000

def originalBlock22 :=
  original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++ original25.surfaceBody

def originalWrites22 : List (RegionName × Nat) := [(("vslice_backward":RegionName),2048), (("vslice_backward_1":RegionName),2048), (("vadd_4":RegionName),2048), (("out":RegionName),2048)]

def candidateBlock22 :=
  candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody

def candidateWrites22 : List (RegionName × Nat) := [(("candidate_vslice_backward":RegionName),2048), (("candidate_vslice_backward_1":RegionName),2048), (("candidate_vadd_4":RegionName),2048), (("out":RegionName),2048)]

structure Block22 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model (withBf16Sums rest)) bounds originalBlock22 s x
  candidateTrace : Trace (model (withBf16Sums rest)) bounds candidateBlock22 t y
  same : ∀ i, i<2048 → x.mem "out" i=y.mem "out" i
  originalFrame : ∀ r i, FrameOutside originalWrites22 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites22 r i → y.mem r i=t.mem r i

theorem execute_block22 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (pair19 : Paired4 "vadd_2" "candidate_vadd_2" s t)
    (pair21 : Paired4 "vadd_3" "candidate_vadd_3" s t)
    : ∃ x y, Block22 rest bounds s t x y := by
  obtain ⟨x22,stepx22⟩ := executeOriginal22 rest bounds fit s
  obtain ⟨y22,stepy22⟩ := executeCandidate22 rest bounds fit t
  obtain ⟨x23,stepx23⟩ := executeOriginal23 rest bounds fit x22
  obtain ⟨y23,stepy23⟩ := executeCandidate23 rest bounds fit y22
  obtain ⟨x24,stepx24⟩ := executeOriginal24 rest bounds fit x23
  obtain ⟨y24,stepy24⟩ := executeCandidate24 rest bounds fit y23
  obtain ⟨x25,stepx25⟩ := executeOriginal25 rest bounds fit x24
  obtain ⟨y25,stepy25⟩ := executeCandidate25 rest bounds fit y24
  have result22 := agree22 rest bounds s t x22 y22 stepx22 stepy22 pair19
  have at23pair21 : Paired4 "vadd_3" "candidate_vadd_3" x22 y22 := by
    intro b r i
    rw [stepx22.frame ("vadd_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("candidate_vadd_3":RegionName) _ (Or.inl (by decide))]
    exact pair21 b r i
  have result23 := agree23 rest bounds x22 y22 x23 y23 stepx23 stepy23 at23pair21
  have at24pair22 : Paired8 "vslice_backward" "candidate_vslice_backward" x23 y23 := by
    intro b r i
    rw [stepx23.frame ("vslice_backward":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("candidate_vslice_backward":RegionName) _ (Or.inl (by decide))]
    exact result22 b r i
  have result24 := agree24 rest bounds x23 y23 x24 y24 stepx24 stepy24 at24pair22 result23
  have result25 := agree25 rest bounds x24 y24 x25 y25 stepx25 stepy25 result24
  refine ⟨x25, y25, stepx22.trace.concat (stepx23.trace.concat (stepx24.trace.concat (stepx25.trace))), stepy22.trace.concat (stepy23.trace.concat (stepy24.trace.concat (stepy25.trace))), result25, ?_, ?_⟩
  · intro r i outside
    rw [stepx25.frame r i (outside ("out",2048) (by decide))]
    rw [stepx24.frame r i (outside ("vadd_4",2048) (by decide))]
    rw [stepx23.frame r i (outside ("vslice_backward_1",2048) (by decide))]
    rw [stepx22.frame r i (outside ("vslice_backward",2048) (by decide))]
  · intro r i outside
    rw [stepy25.frame r i (outside ("out",2048) (by decide))]
    rw [stepy24.frame r i (outside ("candidate_vadd_4",2048) (by decide))]
    rw [stepy23.frame r i (outside ("candidate_vslice_backward_1",2048) (by decide))]
    rw [stepy22.frame r i (outside ("candidate_vslice_backward",2048) (by decide))]

#axiomsClean execute_block22
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep18
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep19
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep20
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep21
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

def originalBlock18 :=
  original18.surfaceBody ++ original19.surfaceBody ++ original20.surfaceBody ++ original21.surfaceBody

def originalWrites18 : List (RegionName × Nat) := [(("vmul_17":RegionName),1024), (("vadd_2":RegionName),1024), (("vmul_18":RegionName),1024), (("vadd_3":RegionName),1024)]

def candidateBlock18 :=
  candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody ++ candidate21.surfaceBody

def candidateWrites18 : List (RegionName × Nat) := [(("candidate_vmul_15":RegionName),1024), (("candidate_vadd_2":RegionName),1024), (("candidate_vmul_16":RegionName),1024), (("candidate_vadd_3":RegionName),1024)]

structure Block18 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model (withBf16Sums rest)) bounds originalBlock18 s x
  candidateTrace : Trace (model (withBf16Sums rest)) bounds candidateBlock18 t y
  pair19 : Paired4 "vadd_2" "candidate_vadd_2" x y
  pair21 : Paired4 "vadd_3" "candidate_vadd_3" x y
  originalFrame : ∀ r i, FrameOutside originalWrites18 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites18 r i → y.mem r i=t.mem r i

theorem execute_block18 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (pair14 : Paired8 "vsum_1" "candidate_vsum_1" s t)
    (pair15 : Paired4 "vmul_15" "candidate_vmul_13" s t)
    (pair16 : Paired4 "vmul_16" "candidate_vmul_14" s t)
    (pair17 : Paired4 "vneg" "candidate_vneg" s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : ∃ x y, Block18 rest bounds s t x y := by
  obtain ⟨x18,stepx18⟩ := executeOriginal18 rest bounds fit s
  obtain ⟨y18,stepy18⟩ := executeCandidate18 rest bounds fit t
  obtain ⟨x19,stepx19⟩ := executeOriginal19 rest bounds fit x18
  obtain ⟨y19,stepy19⟩ := executeCandidate19 rest bounds fit y18
  obtain ⟨x20,stepx20⟩ := executeOriginal20 rest bounds fit x19
  obtain ⟨y20,stepy20⟩ := executeCandidate20 rest bounds fit y19
  obtain ⟨x21,stepx21⟩ := executeOriginal21 rest bounds fit x20
  obtain ⟨y21,stepy21⟩ := executeCandidate21 rest bounds fit y20
  have result18 := agree18 rest bounds s t x18 y18 stepx18 stepy18 pair17 sin
  have at19pair16 : Paired4 "vmul_16" "candidate_vmul_14" x18 y18 := by
    intro b r i
    rw [stepx18.frame ("vmul_16":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vmul_14":RegionName) _ (Or.inl (by decide))]
    exact pair16 b r i
  have result19 := agree19 rest bounds x18 y18 x19 y19 stepx19 stepy19 at19pair16 result18
  have at20pair14 : Paired8 "vsum_1" "candidate_vsum_1" x19 y19 := by
    intro b r i
    rw [stepx19.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    exact pair14 b r i
  have at20cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x19 y19 := by
    intro r i half
    rw [stepx19.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have result20 := agree20 rest bounds x19 y19 x20 y20 stepx20 stepy20 at20pair14 at20cos
  have at21pair15 : Paired4 "vmul_15" "candidate_vmul_13" x20 y20 := by
    intro b r i
    rw [stepx20.frame ("vmul_15":RegionName) _ (Or.inl (by decide))]
    rw [stepx19.frame ("vmul_15":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("vmul_15":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("candidate_vmul_13":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("candidate_vmul_13":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vmul_13":RegionName) _ (Or.inl (by decide))]
    exact pair15 b r i
  have result21 := agree21 rest bounds x20 y20 x21 y21 stepx21 stepy21 at21pair15 result20
  have finalpair19 : Paired4 "vadd_2" "candidate_vadd_2" x21 y21 := by
    intro b r i
    rw [stepx21.frame ("vadd_2":RegionName) _ (Or.inl (by decide))]
    rw [stepx20.frame ("vadd_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("candidate_vadd_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("candidate_vadd_2":RegionName) _ (Or.inl (by decide))]
    exact result19 b r i
  refine ⟨x21, y21, stepx18.trace.concat (stepx19.trace.concat (stepx20.trace.concat (stepx21.trace))), stepy18.trace.concat (stepy19.trace.concat (stepy20.trace.concat (stepy21.trace))), finalpair19, result21, ?_, ?_⟩
  · intro r i outside
    rw [stepx21.frame r i (outside ("vadd_3",1024) (by decide))]
    rw [stepx20.frame r i (outside ("vmul_18",1024) (by decide))]
    rw [stepx19.frame r i (outside ("vadd_2",1024) (by decide))]
    rw [stepx18.frame r i (outside ("vmul_17",1024) (by decide))]
  · intro r i outside
    rw [stepy21.frame r i (outside ("candidate_vadd_3",1024) (by decide))]
    rw [stepy20.frame r i (outside ("candidate_vmul_16",1024) (by decide))]
    rw [stepy19.frame r i (outside ("candidate_vadd_2",1024) (by decide))]
    rw [stepy18.frame r i (outside ("candidate_vmul_15",1024) (by decide))]

#axiomsClean execute_block18
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

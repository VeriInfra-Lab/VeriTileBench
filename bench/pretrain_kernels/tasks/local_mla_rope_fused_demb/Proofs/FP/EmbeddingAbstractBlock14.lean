import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep15
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep16
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingStep17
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

def originalBlock14 :=
  original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ original17.surfaceBody

def originalWrites14 : List (RegionName × Nat) := [(("vsum_1":RegionName),2048), (("vmul_15":RegionName),1024), (("vmul_16":RegionName),1024), (("vneg":RegionName),1024)]

def candidateBlock14 :=
  candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody

def candidateWrites14 : List (RegionName × Nat) := [(("candidate_vsum_1":RegionName),2048), (("candidate_vmul_13":RegionName),1024), (("candidate_vmul_14":RegionName),1024), (("candidate_vneg":RegionName),1024)]

structure Block14 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model (withBf16Sums rest)) bounds originalBlock14 s x
  candidateTrace : Trace (model (withBf16Sums rest)) bounds candidateBlock14 t y
  pair14 : Paired8 "vsum_1" "candidate_vsum_1" x y
  pair15 : Paired4 "vmul_15" "candidate_vmul_13" x y
  pair16 : Paired4 "vmul_16" "candidate_vmul_14" x y
  pair17 : Paired4 "vneg" "candidate_vneg" x y
  cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x y
  sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x y
  originalFrame : ∀ r i, FrameOutside originalWrites14 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites14 r i → y.mem r i=t.mem r i

theorem execute_block14 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (input : ∀ i, i<196608 → s.mem "input0" i=t.mem "input0" i)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : ∃ x y, Block14 rest bounds s t x y := by
  obtain ⟨x14,stepx14⟩ := executeOriginal14 rest bounds fit s
  obtain ⟨y14,stepy14⟩ := executeCandidate14 rest bounds fit t
  obtain ⟨x15,stepx15⟩ := executeOriginal15 rest bounds fit x14
  obtain ⟨y15,stepy15⟩ := executeCandidate15 rest bounds fit y14
  obtain ⟨x16,stepx16⟩ := executeOriginal16 rest bounds fit x15
  obtain ⟨y16,stepy16⟩ := executeCandidate16 rest bounds fit y15
  obtain ⟨x17,stepx17⟩ := executeOriginal17 rest bounds fit x16
  obtain ⟨y17,stepy17⟩ := executeCandidate17 rest bounds fit y16
  have result14 := agree14 rest bounds s t x14 y14 stepx14 stepy14 input
  have at15sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x14 y14 := by
    intro r i half
    rw [stepx14.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    exact sin r i half
  have result15 := agree15 rest bounds x14 y14 x15 y15 stepx15 stepy15 result14 at15sin
  have at16pair14 : Paired8 "vsum_1" "candidate_vsum_1" x15 y15 := by
    intro b r i
    rw [stepx15.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    exact result14 b r i
  have at16cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x15 y15 := by
    intro r i half
    rw [stepx15.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have result16 := agree16 rest bounds x15 y15 x16 y16 stepx16 stepy16 at16pair14 at16cos
  have at17pair14 : Paired8 "vsum_1" "candidate_vsum_1" x16 y16 := by
    intro b r i
    rw [stepx16.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    exact result14 b r i
  have result17 := agree17 rest bounds x16 y16 x17 y17 stepx17 stepy17 at17pair14
  have finalpair14 : Paired8 "vsum_1" "candidate_vsum_1" x17 y17 := by
    intro b r i
    rw [stepx17.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vsum_1":RegionName) _ (Or.inl (by decide))]
    exact result14 b r i
  have finalpair15 : Paired4 "vmul_15" "candidate_vmul_13" x17 y17 := by
    intro b r i
    rw [stepx17.frame ("vmul_15":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("vmul_15":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("candidate_vmul_13":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("candidate_vmul_13":RegionName) _ (Or.inl (by decide))]
    exact result15 b r i
  have finalpair16 : Paired4 "vmul_16" "candidate_vmul_14" x17 y17 := by
    intro b r i
    rw [stepx17.frame ("vmul_16":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("candidate_vmul_14":RegionName) _ (Or.inl (by decide))]
    exact result16 b r i
  have finalcos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x17 y17 := by
    intro r i half
    rw [stepx17.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have finalsin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x17 y17 := by
    intro r i half
    rw [stepx17.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    exact sin r i half
  refine ⟨x17, y17, stepx14.trace.concat (stepx15.trace.concat (stepx16.trace.concat (stepx17.trace))), stepy14.trace.concat (stepy15.trace.concat (stepy16.trace.concat (stepy17.trace))), finalpair14, finalpair15, finalpair16, result17, finalcos, finalsin, ?_, ?_⟩
  · intro r i outside
    rw [stepx17.frame r i (outside ("vneg",1024) (by decide))]
    rw [stepx16.frame r i (outside ("vmul_16",1024) (by decide))]
    rw [stepx15.frame r i (outside ("vmul_15",1024) (by decide))]
    rw [stepx14.frame r i (outside ("vsum_1",2048) (by decide))]
  · intro r i outside
    rw [stepy17.frame r i (outside ("candidate_vneg",1024) (by decide))]
    rw [stepy16.frame r i (outside ("candidate_vmul_14",1024) (by decide))]
    rw [stepy15.frame r i (outside ("candidate_vmul_13",1024) (by decide))]
    rw [stepy14.frame r i (outside ("candidate_vsum_1",2048) (by decide))]

#axiomsClean execute_block14
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

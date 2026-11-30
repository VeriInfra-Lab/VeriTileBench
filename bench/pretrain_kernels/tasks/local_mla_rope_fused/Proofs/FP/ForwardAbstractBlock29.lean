import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep29
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep30
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep31
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12500000

def originalBlock29 :=
  original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody

def originalWrites29 : List (RegionName × Nat) := [(("vcat_6":RegionName),73728), (("vcat_7":RegionName),196608), (("out":RegionName),196608)]

def candidateBlock29 :=
  candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody

def candidateWrites29 : List (RegionName × Nat) := [(("candidate_vcat_5":RegionName),73728), (("candidate_vcat_6":RegionName),196608), (("out":RegionName),196608)]

structure Block29 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) bounds originalBlock29 s x
  candidateTrace : Trace (model rest) bounds candidateBlock29 t y
  same : ∀ i, i<196608 → x.mem "out" i=y.mem "out" i
  originalFrame : ∀ r i, FrameOutside originalWrites29 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites29 r i → y.mem r i=t.mem r i

theorem execute_block29 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (pair27 : K8 "vcat_4" "candidate_vcat_4" s t)
    (pair28 : Q24 "vcat_5" "candidate_vcat_3" s t)
    (keyResidual : SameInput "input1" 98304 s t)
    : ∃ x y, Block29 rest bounds s t x y := by
  obtain ⟨x29,stepx29⟩ := executeOriginal29 rest bounds fit s
  obtain ⟨y29,stepy29⟩ := executeCandidate29 rest bounds fit t
  obtain ⟨x30,stepx30⟩ := executeOriginal30 rest bounds fit x29
  obtain ⟨y30,stepy30⟩ := executeCandidate30 rest bounds fit y29
  obtain ⟨x31,stepx31⟩ := executeOriginal31 rest bounds fit x30
  obtain ⟨y31,stepy31⟩ := executeCandidate31 rest bounds fit y30
  have result29 := agree29 rest bounds s t x29 y29 stepx29 stepy29 keyResidual pair27
  have at30pair28 : Q24 "vcat_5" "candidate_vcat_3" x29 y29 := by
    intro b h r i
    rw [stepx29.frame ("vcat_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy29.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    exact pair28 b h r i
  have at30keyResidual : SameInput "input1" 98304 x29 y29 := by
    intro offset fits
    rw [stepx29.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy29.frame ("input1":RegionName) _ (Or.inl (by decide))]
    exact keyResidual offset fits
  have result30 := agree30 rest bounds x29 y29 x30 y30 stepx30 stepy30 at30pair28 result29 at30keyResidual
  have result31 := agree31 rest bounds x30 y30 x31 y31 stepx31 stepy31 result30
  refine ⟨x31, y31, stepx29.trace.concat (stepx30.trace.concat (stepx31.trace)), stepy29.trace.concat (stepy30.trace.concat (stepy31.trace)), result31, ?_, ?_⟩
  · intro r i outside
    rw [stepx31.frame r i (outside ("out",196608) (by decide))]
    rw [stepx30.frame r i (outside ("vcat_7",196608) (by decide))]
    rw [stepx29.frame r i (outside ("vcat_6",73728) (by decide))]
  · intro r i outside
    rw [stepy31.frame r i (outside ("out",196608) (by decide))]
    rw [stepy30.frame r i (outside ("candidate_vcat_6",196608) (by decide))]
    rw [stepy29.frame r i (outside ("candidate_vcat_5",73728) (by decide))]

#axiomsClean execute_block29
end
end VeriTile.Triton.FP.MLARotary.Forward

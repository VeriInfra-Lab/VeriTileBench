import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep18
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep19
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep20
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12500000

def originalBlock18 :=
  original18.surfaceBody ++ original19.surfaceBody ++ original20.surfaceBody

def originalWrites18 : List (RegionName × Nat) := [(("vmul_10":RegionName),12288), (("vadd":RegionName),12288), (("vcat_3":RegionName),24576)]

def candidateBlock18 :=
  candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody

def candidateWrites18 : List (RegionName × Nat) := [(("candidate_vmul_8":RegionName),12288), (("candidate_vadd":RegionName),12288), (("candidate_vcat_2":RegionName),24576)]

structure Block18 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) bounds originalBlock18 s x
  candidateTrace : Trace (model rest) bounds candidateBlock18 t y
  pair20 : Q8 "vcat_3" "candidate_vcat_2" x y
  qInput : SameInput "input0" 73728 x y
  kInput : SameInput "input2" 2048 x y
  keyResidual : SameInput "input1" 98304 x y
  cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x y
  sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x y
  originalFrame : ∀ r i, FrameOutside originalWrites18 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites18 r i → y.mem r i=t.mem r i

theorem execute_block18 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (pair16 : Q4 "vsub" "candidate_vsub" s t)
    (pair17 : Q4 "vmul_9" "candidate_vmul_7" s t)
    (qInput : SameInput "input0" 73728 s t)
    (kInput : SameInput "input2" 2048 s t)
    (keyResidual : SameInput "input1" 98304 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : ∃ x y, Block18 rest bounds s t x y := by
  obtain ⟨x18,stepx18⟩ := executeOriginal18 rest bounds fit s
  obtain ⟨y18,stepy18⟩ := executeCandidate18 rest bounds fit t
  obtain ⟨x19,stepx19⟩ := executeOriginal19 rest bounds fit x18
  obtain ⟨y19,stepy19⟩ := executeCandidate19 rest bounds fit y18
  obtain ⟨x20,stepx20⟩ := executeOriginal20 rest bounds fit x19
  obtain ⟨y20,stepy20⟩ := executeCandidate20 rest bounds fit y19
  have result18 := agree18 rest bounds s t x18 y18 stepx18 stepy18 qInput sin
  have at19pair17 : Q4 "vmul_9" "candidate_vmul_7" x18 y18 := by
    intro b h r i
    rw [stepx18.frame ("vmul_9":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vmul_7":RegionName) _ (Or.inl (by decide))]
    exact pair17 b h r i
  have result19 := agree19 rest bounds x18 y18 x19 y19 stepx19 stepy19 at19pair17 result18
  have at20pair16 : Q4 "vsub" "candidate_vsub" x19 y19 := by
    intro b h r i
    rw [stepx19.frame ("vsub":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("vsub":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("candidate_vsub":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vsub":RegionName) _ (Or.inl (by decide))]
    exact pair16 b h r i
  have result20 := agree20 rest bounds x19 y19 x20 y20 stepx20 stepy20 at20pair16 result19
  have finalqInput : SameInput "input0" 73728 x20 y20 := by
    intro offset fits
    rw [stepx20.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx19.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("input0":RegionName) _ (Or.inl (by decide))]
    exact qInput offset fits
  have finalkInput : SameInput "input2" 2048 x20 y20 := by
    intro offset fits
    rw [stepx20.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx19.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("input2":RegionName) _ (Or.inl (by decide))]
    exact kInput offset fits
  have finalkeyResidual : SameInput "input1" 98304 x20 y20 := by
    intro offset fits
    rw [stepx20.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx19.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("input1":RegionName) _ (Or.inl (by decide))]
    exact keyResidual offset fits
  have finalcos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x20 y20 := by
    intro r i half
    rw [stepx20.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx19.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have finalsin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x20 y20 := by
    intro r i half
    rw [stepx20.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx19.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx18.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepy20.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy19.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy18.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    exact sin r i half
  refine ⟨x20, y20, stepx18.trace.concat (stepx19.trace.concat (stepx20.trace)), stepy18.trace.concat (stepy19.trace.concat (stepy20.trace)), result20, finalqInput, finalkInput, finalkeyResidual, finalcos, finalsin, ?_, ?_⟩
  · intro r i outside
    rw [stepx20.frame r i (outside ("vcat_3",24576) (by decide))]
    rw [stepx19.frame r i (outside ("vadd",12288) (by decide))]
    rw [stepx18.frame r i (outside ("vmul_10",12288) (by decide))]
  · intro r i outside
    rw [stepy20.frame r i (outside ("candidate_vcat_2",24576) (by decide))]
    rw [stepy19.frame r i (outside ("candidate_vadd",12288) (by decide))]
    rw [stepy18.frame r i (outside ("candidate_vmul_8",12288) (by decide))]

#axiomsClean execute_block18
end
end VeriTile.Triton.FP.MLARotary.Forward

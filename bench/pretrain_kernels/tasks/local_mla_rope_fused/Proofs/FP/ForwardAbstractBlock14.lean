import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep14
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep15
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep16
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep17
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12500000

def originalBlock14 :=
  original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ original17.surfaceBody

def originalWrites14 : List (RegionName × Nat) := [(("vmul_7":RegionName),12288), (("vmul_8":RegionName),12288), (("vsub":RegionName),12288), (("vmul_9":RegionName),12288)]

def candidateBlock14 :=
  candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody

def candidateWrites14 : List (RegionName × Nat) := [(("candidate_vmul_5":RegionName),12288), (("candidate_vmul_6":RegionName),12288), (("candidate_vsub":RegionName),12288), (("candidate_vmul_7":RegionName),12288)]

structure Block14 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) bounds originalBlock14 s x
  candidateTrace : Trace (model rest) bounds candidateBlock14 t y
  pair16 : Q4 "vsub" "candidate_vsub" x y
  pair17 : Q4 "vmul_9" "candidate_vmul_7" x y
  qInput : SameInput "input0" 73728 x y
  kInput : SameInput "input2" 2048 x y
  keyResidual : SameInput "input1" 98304 x y
  cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x y
  sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x y
  originalFrame : ∀ r i, FrameOutside originalWrites14 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites14 r i → y.mem r i=t.mem r i

theorem execute_block14 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (qInput : SameInput "input0" 73728 s t)
    (kInput : SameInput "input2" 2048 s t)
    (keyResidual : SameInput "input1" 98304 s t)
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
  have result14 := agree14 rest bounds s t x14 y14 stepx14 stepy14 qInput cos
  have at15qInput : SameInput "input0" 73728 x14 y14 := by
    intro offset fits
    rw [stepx14.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("input0":RegionName) _ (Or.inl (by decide))]
    exact qInput offset fits
  have at15sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x14 y14 := by
    intro r i half
    rw [stepx14.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    exact sin r i half
  have result15 := agree15 rest bounds x14 y14 x15 y15 stepx15 stepy15 at15qInput at15sin
  have at16pair14 : Q4 "vmul_7" "candidate_vmul_5" x15 y15 := by
    intro b h r i
    rw [stepx15.frame ("vmul_7":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vmul_5":RegionName) _ (Or.inl (by decide))]
    exact result14 b h r i
  have result16 := agree16 rest bounds x15 y15 x16 y16 stepx16 stepy16 at16pair14 result15
  have at17qInput : SameInput "input0" 73728 x16 y16 := by
    intro offset fits
    rw [stepx16.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("input0":RegionName) _ (Or.inl (by decide))]
    exact qInput offset fits
  have at17cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x16 y16 := by
    intro r i half
    rw [stepx16.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have result17 := agree17 rest bounds x16 y16 x17 y17 stepx17 stepy17 at17qInput at17cos
  have finalpair16 : Q4 "vsub" "candidate_vsub" x17 y17 := by
    intro b h r i
    rw [stepx17.frame ("vsub":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("candidate_vsub":RegionName) _ (Or.inl (by decide))]
    exact result16 b h r i
  have finalqInput : SameInput "input0" 73728 x17 y17 := by
    intro offset fits
    rw [stepx17.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("input0":RegionName) _ (Or.inl (by decide))]
    exact qInput offset fits
  have finalkInput : SameInput "input2" 2048 x17 y17 := by
    intro offset fits
    rw [stepx17.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("input2":RegionName) _ (Or.inl (by decide))]
    exact kInput offset fits
  have finalkeyResidual : SameInput "input1" 98304 x17 y17 := by
    intro offset fits
    rw [stepx17.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx16.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx15.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx14.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy17.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy16.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy15.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy14.frame ("input1":RegionName) _ (Or.inl (by decide))]
    exact keyResidual offset fits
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
  refine ⟨x17, y17, stepx14.trace.concat (stepx15.trace.concat (stepx16.trace.concat (stepx17.trace))), stepy14.trace.concat (stepy15.trace.concat (stepy16.trace.concat (stepy17.trace))), finalpair16, result17, finalqInput, finalkInput, finalkeyResidual, finalcos, finalsin, ?_, ?_⟩
  · intro r i outside
    rw [stepx17.frame r i (outside ("vmul_9",12288) (by decide))]
    rw [stepx16.frame r i (outside ("vsub",12288) (by decide))]
    rw [stepx15.frame r i (outside ("vmul_8",12288) (by decide))]
    rw [stepx14.frame r i (outside ("vmul_7",12288) (by decide))]
  · intro r i outside
    rw [stepy17.frame r i (outside ("candidate_vmul_7",12288) (by decide))]
    rw [stepy16.frame r i (outside ("candidate_vsub",12288) (by decide))]
    rw [stepy15.frame r i (outside ("candidate_vmul_6",12288) (by decide))]
    rw [stepy14.frame r i (outside ("candidate_vmul_5",12288) (by decide))]

#axiomsClean execute_block14
end
end VeriTile.Triton.FP.MLARotary.Forward

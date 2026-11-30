import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep21
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep22
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep23
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep24
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep25
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep26
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep27
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep28
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12500000

def originalBlock21 :=
  original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++ original25.surfaceBody ++ original26.surfaceBody ++ original27.surfaceBody ++ original28.surfaceBody

def originalWrites21 : List (RegionName × Nat) := [(("vmul_11":RegionName),1024), (("vmul_12":RegionName),1024), (("vsub_1":RegionName),1024), (("vmul_13":RegionName),1024), (("vmul_14":RegionName),1024), (("vadd_1":RegionName),1024), (("vcat_4":RegionName),2048), (("vcat_5":RegionName),73728)]

def candidateBlock21 :=
  candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody

def candidateWrites21 : List (RegionName × Nat) := [(("candidate_vcat_3":RegionName),73728), (("candidate_vmul_9":RegionName),1024), (("candidate_vmul_10":RegionName),1024), (("candidate_vsub_1":RegionName),1024), (("candidate_vmul_11":RegionName),1024), (("candidate_vmul_12":RegionName),1024), (("candidate_vadd_1":RegionName),1024), (("candidate_vcat_4":RegionName),2048)]

structure Block21 (rest : Algebra Word) (bounds : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) bounds originalBlock21 s x
  candidateTrace : Trace (model rest) bounds candidateBlock21 t y
  pair27 : K8 "vcat_4" "candidate_vcat_4" x y
  pair28 : Q24 "vcat_5" "candidate_vcat_3" x y
  keyResidual : SameInput "input1" 98304 x y
  originalFrame : ∀ r i, FrameOutside originalWrites21 r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, FrameOutside candidateWrites21 r i → y.mem r i=t.mem r i

theorem execute_block21 (rest : Algebra Word) (bounds : RegionName→Nat) (fit : Caps bounds) (s t : State Word)
    (pair20 : Q8 "vcat_3" "candidate_vcat_2" s t)
    (qInput : SameInput "input0" 73728 s t)
    (kInput : SameInput "input2" 2048 s t)
    (keyResidual : SameInput "input1" 98304 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : ∃ x y, Block21 rest bounds s t x y := by
  obtain ⟨x21,stepx21⟩ := executeOriginal21 rest bounds fit s
  obtain ⟨y21,stepy21⟩ := executeCandidate21 rest bounds fit t
  obtain ⟨x22,stepx22⟩ := executeOriginal22 rest bounds fit x21
  obtain ⟨y22,stepy22⟩ := executeCandidate22 rest bounds fit y21
  obtain ⟨x23,stepx23⟩ := executeOriginal23 rest bounds fit x22
  obtain ⟨y23,stepy23⟩ := executeCandidate23 rest bounds fit y22
  obtain ⟨x24,stepx24⟩ := executeOriginal24 rest bounds fit x23
  obtain ⟨y24,stepy24⟩ := executeCandidate24 rest bounds fit y23
  obtain ⟨x25,stepx25⟩ := executeOriginal25 rest bounds fit x24
  obtain ⟨y25,stepy25⟩ := executeCandidate25 rest bounds fit y24
  obtain ⟨x26,stepx26⟩ := executeOriginal26 rest bounds fit x25
  obtain ⟨y26,stepy26⟩ := executeCandidate26 rest bounds fit y25
  obtain ⟨x27,stepx27⟩ := executeOriginal27 rest bounds fit x26
  obtain ⟨y27,stepy27⟩ := executeCandidate27 rest bounds fit y26
  obtain ⟨x28,stepx28⟩ := executeOriginal28 rest bounds fit x27
  obtain ⟨y28,stepy28⟩ := executeCandidate28 rest bounds fit y27
  have at21kInput : SameInput "input2" 2048 s y21 := by
    intro offset fits
    rw [stepy21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    exact kInput offset fits
  have at21cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s y21 := by
    intro r i half
    rw [stepy21.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have result21 := agree21 rest bounds s y21 x21 y22 stepx21 stepy22 at21kInput at21cos
  have at22kInput : SameInput "input2" 2048 x21 y22 := by
    intro offset fits
    rw [stepx21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    exact kInput offset fits
  have at22sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x21 y22 := by
    intro r i half
    rw [stepx21.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    exact sin r i half
  have result22 := agree22 rest bounds x21 y22 x22 y23 stepx22 stepy23 at22kInput at22sin
  have at23pair21 : K4 "vmul_11" "candidate_vmul_9" x22 y23 := by
    intro b r i
    rw [stepx22.frame ("vmul_11":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("candidate_vmul_9":RegionName) _ (Or.inl (by decide))]
    exact result21 b r i
  have result23 := agree23 rest bounds x22 y23 x23 y24 stepx23 stepy24 at23pair21 result22
  have at24kInput : SameInput "input2" 2048 x23 y24 := by
    intro offset fits
    rw [stepx23.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy24.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    exact kInput offset fits
  have at24cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" x23 y24 := by
    intro r i half
    rw [stepx23.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
    rw [stepy24.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("candidate_vto_copy_1":RegionName) _ (Or.inl (by decide))]
    exact cos r i half
  have result24 := agree24 rest bounds x23 y24 x24 y25 stepx24 stepy25 at24kInput at24cos
  have at25kInput : SameInput "input2" 2048 x24 y25 := by
    intro offset fits
    rw [stepx24.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx23.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy25.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy24.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("input2":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("input2":RegionName) _ (Or.inl (by decide))]
    exact kInput offset fits
  have at25sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" x24 y25 := by
    intro r i half
    rw [stepx24.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx23.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("vto_copy_6":RegionName) _ (Or.inl (by decide))]
    rw [stepy25.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy24.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("candidate_vto_copy_2":RegionName) _ (Or.inl (by decide))]
    exact sin r i half
  have result25 := agree25 rest bounds x24 y25 x25 y26 stepx25 stepy26 at25kInput at25sin
  have at26pair24 : K4 "vmul_13" "candidate_vmul_11" x25 y26 := by
    intro b r i
    rw [stepx25.frame ("vmul_13":RegionName) _ (Or.inl (by decide))]
    rw [stepy26.frame ("candidate_vmul_11":RegionName) _ (Or.inl (by decide))]
    exact result24 b r i
  have result26 := agree26 rest bounds x25 y26 x26 y27 stepx26 stepy27 at26pair24 result25
  have at27pair23 : K4 "vsub_1" "candidate_vsub_1" x26 y27 := by
    intro b r i
    rw [stepx26.frame ("vsub_1":RegionName) _ (Or.inl (by decide))]
    rw [stepx25.frame ("vsub_1":RegionName) _ (Or.inl (by decide))]
    rw [stepx24.frame ("vsub_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy27.frame ("candidate_vsub_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy26.frame ("candidate_vsub_1":RegionName) _ (Or.inl (by decide))]
    rw [stepy25.frame ("candidate_vsub_1":RegionName) _ (Or.inl (by decide))]
    exact result23 b r i
  have result27 := agree27 rest bounds x26 y27 x27 y28 stepx27 stepy28 at27pair23 result26
  have at28qInput : SameInput "input0" 73728 x27 t := by
    intro offset fits
    rw [stepx27.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx26.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx25.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx24.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx23.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("input0":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("input0":RegionName) _ (Or.inl (by decide))]
    exact qInput offset fits
  have at28pair20 : Q8 "vcat_3" "candidate_vcat_2" x27 t := by
    intro b h r i
    rw [stepx27.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepx26.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepx25.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepx24.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepx23.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("vcat_3":RegionName) _ (Or.inl (by decide))]
    exact pair20 b h r i
  have result28 := agree28 rest bounds x27 t x28 y21 stepx28 stepy21 at28qInput at28pair20
  have finalpair27 : K8 "vcat_4" "candidate_vcat_4" x28 y28 := by
    intro b r i
    rw [stepx28.frame ("vcat_4":RegionName) _ (Or.inl (by decide))]
    exact result27 b r i
  have finalpair28 : Q24 "vcat_5" "candidate_vcat_3" x28 y28 := by
    intro b h r i
    rw [stepy28.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy27.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy26.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy25.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy24.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("candidate_vcat_3":RegionName) _ (Or.inl (by decide))]
    exact result28 b h r i
  have finalkeyResidual : SameInput "input1" 98304 x28 y28 := by
    intro offset fits
    rw [stepx28.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx27.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx26.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx25.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx24.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx23.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx22.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepx21.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy28.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy27.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy26.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy25.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy24.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy23.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy22.frame ("input1":RegionName) _ (Or.inl (by decide))]
    rw [stepy21.frame ("input1":RegionName) _ (Or.inl (by decide))]
    exact keyResidual offset fits
  refine ⟨x28, y28, stepx21.trace.concat (stepx22.trace.concat (stepx23.trace.concat (stepx24.trace.concat (stepx25.trace.concat (stepx26.trace.concat (stepx27.trace.concat (stepx28.trace))))))), stepy21.trace.concat (stepy22.trace.concat (stepy23.trace.concat (stepy24.trace.concat (stepy25.trace.concat (stepy26.trace.concat (stepy27.trace.concat (stepy28.trace))))))), finalpair27, finalpair28, finalkeyResidual, ?_, ?_⟩
  · intro r i outside
    rw [stepx28.frame r i (outside ("vcat_5",73728) (by decide))]
    rw [stepx27.frame r i (outside ("vcat_4",2048) (by decide))]
    rw [stepx26.frame r i (outside ("vadd_1",1024) (by decide))]
    rw [stepx25.frame r i (outside ("vmul_14",1024) (by decide))]
    rw [stepx24.frame r i (outside ("vmul_13",1024) (by decide))]
    rw [stepx23.frame r i (outside ("vsub_1",1024) (by decide))]
    rw [stepx22.frame r i (outside ("vmul_12",1024) (by decide))]
    rw [stepx21.frame r i (outside ("vmul_11",1024) (by decide))]
  · intro r i outside
    rw [stepy28.frame r i (outside ("candidate_vcat_4",2048) (by decide))]
    rw [stepy27.frame r i (outside ("candidate_vadd_1",1024) (by decide))]
    rw [stepy26.frame r i (outside ("candidate_vmul_12",1024) (by decide))]
    rw [stepy25.frame r i (outside ("candidate_vmul_11",1024) (by decide))]
    rw [stepy24.frame r i (outside ("candidate_vsub_1",1024) (by decide))]
    rw [stepy23.frame r i (outside ("candidate_vmul_10",1024) (by decide))]
    rw [stepy22.frame r i (outside ("candidate_vmul_9",1024) (by decide))]
    rw [stepy21.frame r i (outside ("candidate_vcat_3",73728) (by decide))]

#axiomsClean execute_block21
end
end VeriTile.Triton.FP.MLARotary.Forward

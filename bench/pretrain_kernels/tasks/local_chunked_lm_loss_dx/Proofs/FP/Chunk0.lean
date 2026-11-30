import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Prelude
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate4Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixLink3_4
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate5Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense4_5
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate6Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairReduce5_6
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate7Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairReduce6_7
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate8Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense7_8
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate9Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense8_9
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate10Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairReduce9_10
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate11Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate12Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate13Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate14Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate15Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate16Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate17Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate18Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate19Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.UpstreamCandidate19
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate20Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense11_20
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate21Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense12_21
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate22Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense13_22
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate23Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense14_23
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate24Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense15_24
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate25Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense16_25
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate26Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense17_26
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate27Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense18_27
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate28Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairReduce19_28
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate29Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense20_29
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate30Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense21_30
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate31Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense22_31
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate32Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairIndex23_32
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate33Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense24_33
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate34Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense25_34
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate35Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairIndex26_35
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate36Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairIndex27_36
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate37Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense28_37
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate38Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense29_38
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate39Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairIndex30_39
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate40Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairDense31_40
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate41Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixLink32_41
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate42Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.SliceWrite42

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 39000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def writes0 : List (RegionName × Nat) := [
  (("candidate_vmm_4" : RegionName),98304),
  (("candidate_vto_copy_6" : RegionName),98304),
  (("candidate_vmax_5_value" : RegionName),96),
  (("candidate_vmax_5_index" : RegionName),96),
  (("candidate_vsub_12" : RegionName),98304),
  (("candidate_vexp_4" : RegionName),98304),
  (("candidate_vsum_10" : RegionName),96),
  (("candidate_vlog_4" : RegionName),96),
  (("candidate_vgather_4" : RegionName),96),
  (("candidate_vsub_13" : RegionName),96),
  (("candidate_vsub_14" : RegionName),96),
  (("candidate_vneg_4" : RegionName),96),
  (("candidate_vmul_5" : RegionName),96),
  (("candidate_vsum_11" : RegionName),1),
  (("candidate_vmul_6" : RegionName),1),
  (("candidate_vmul_7" : RegionName),1),
  (("candidate_vmul_8" : RegionName),96),
  (("candidate_vneg_5" : RegionName),96),
  (("candidate_vneg_6" : RegionName),96),
  (("candidate_vsub_15" : RegionName),98304),
  (("candidate_vexp_5" : RegionName),98304),
  (("candidate_vdiv" : RegionName),96),
  (("candidate_vmul_9" : RegionName),98304),
  (("candidate_vneg_7" : RegionName),98304),
  (("candidate_vsum_12" : RegionName),96),
  (("candidate_vadd_4" : RegionName),96),
  (("candidate_vneg_8" : RegionName),98304),
  (("candidate_vscatter_add" : RegionName),96),
  (("candidate_vgather_5" : RegionName),96),
  (("candidate_vadd_5" : RegionName),96),
  (("candidate_vadd_6" : RegionName),98304),
  (("candidate_vscatter" : RegionName),98304),
  (("candidate_vgather_6" : RegionName),96),
  (("candidate_vadd_7" : RegionName),96),
  (("candidate_vadd_8" : RegionName),98304),
  (("candidate_vscatter_1" : RegionName),98304),
  (("candidate_vto_copy_7" : RegionName),98304),
  (("candidate_vmm_5" : RegionName),6144),
  (("candidate_vslice_scatter" : RegionName),20480)]

theorem chunk0 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (seed s : State Word) (ref : Reference rest b seed) (roots : ChunkInputs ref s)
    (admitted : ∀ i, i<320 → 0 ≤ (seed.mem "parameter1" i).read .int)
    : ∃ t, Trace (model rest) b (candidate4.surfaceBody ++ candidate5.surfaceBody ++ candidate6.surfaceBody ++ candidate7.surfaceBody ++ candidate8.surfaceBody ++ candidate9.surfaceBody ++ candidate10.surfaceBody ++ candidate11.surfaceBody ++ candidate12.surfaceBody ++ candidate13.surfaceBody ++ candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody ++ candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody ++ candidate35.surfaceBody ++ candidate36.surfaceBody ++ candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody ++ candidate41.surfaceBody ++ candidate42.surfaceBody) s t ∧
       BF16Corresponds ref.s32 t "vmm_1" "candidate_vslice_scatter" 6144 ∧
       (∀ r i, FrameOutside writes0 r i → t.mem r i=s.mem r i) ∧
       ChunkInputs ref t := by
  have refArgmax : ref.s6=(runOriginal6 rest 320 ref.s5).val :=
    resultOfRun ref.step6 (by rw [←widthOriginal6_exact]; exact (runOriginal6 rest 320 ref.s5).property)
  have inputMatrix : Corresponds seed s "input0" "input0" 0 20480 := by
    intro i _; simp only [Nat.zero_add]; exact roots.matrix i
  have inputLabels : Corresponds seed s "parameter1" "parameter1" 0 320 := by
    intro i _; simp only [Nat.zero_add]; exact roots.labels i
  let s4 := resultCandidate4At rest 96 1024 s
  have t4 := matrixStepCandidate4 rest b fit s
  have read4_6 : Corresponds ref.s2 s "input0" "input0" 0 20480 := by
    intro i inside
    rw [ref.step2.frame "input0" (0+i) (Or.inl (by decide)),
      ref.step1.frame "input0" (0+i) (Or.inl (by decide)),
      ref.step0.frame "input0" (0+i) (Or.inl (by decide))]
    exact inputMatrix i inside
  have read4_10 : Corresponds ref.s2 s "vmul" "candidate_vmul" 0 65536 := by
    intro i inside
    rw [ref.step2.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step1.frame "vmul" (0+i) (Or.inl (by decide))]
    exact roots.weights i inside
  have equal4 := pairMatrixResult3_4 rest b fit ref.s2 s ref.s3 s4 ref.step3 rfl read4_6 read4_10
  obtain ⟨s5,t5⟩ := stepCandidate5 rest b fit s4
  have result5 : s5=(runCandidate5 rest 98304 s4).val :=
    resultOfRun t5 (by rw [←widthCandidate5_exact]; exact (runCandidate5 rest 98304 s4).property)
  have origResult4 : ref.s4=(runOriginal4 rest 327680 ref.s3).val :=
    resultOfRun ref.step4 (by rw [←widthOriginal4_exact]; exact (runOriginal4 rest 327680 ref.s3).property)
  have equal5 : Corresponds ref.s4 s5 "vto_copy_1" "candidate_vto_copy_6" 0 98304 := by
    intro i inside
    rw [origResult4,result5]
    simpa only [Nat.zero_add] using pair4_5 rest 327680 98304 ref.s3 s4 i inside (by omega) inside equal4
  obtain ⟨s6,t6⟩ := stepCandidate6 rest b fit s5
  have result6 : s6=(runCandidate6 rest 96 s5).val :=
    resultOfRun t6 (by rw [←widthCandidate6_exact]; exact (runCandidate6 rest 96 s5).property)
  have origResult5 : ref.s5=(runOriginal5 rest 320 ref.s4).val :=
    resultOfRun ref.step5 (by rw [←widthOriginal5_exact]; exact (runOriginal5 rest 320 ref.s4).property)
  have equal6 : Corresponds ref.s5 s6 "vmax_1_value" "candidate_vmax_5_value" 0 96 := by
    intro i inside
    rw [origResult5,result6]
    simpa only [Nat.zero_add] using pair5_6 rest 320 96 ref.s4 s5 i inside (by omega) inside equal5
  obtain ⟨s7,t7⟩ := stepCandidate7 rest b fit s6
  have read7_34 : Corresponds ref.s5 s6 "vto_copy_1" "candidate_vto_copy_6" 0 98304 := by
    intro i inside
    rw [ref.step5.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      t6.frame "candidate_vto_copy_6" i (Or.inl (by decide))]
    exact equal5 i inside
  have result7 : s7=(runCandidate7 rest 96 s6).val :=
    resultOfRun t7 (by rw [←widthCandidate7_exact]; exact (runCandidate7 rest 96 s6).property)
  have origResult6 : ref.s6=(runOriginal6 rest 320 ref.s5).val :=
    resultOfRun ref.step6 (by rw [←widthOriginal6_exact]; exact (runOriginal6 rest 320 ref.s5).property)
  have equal7 : Corresponds ref.s6 s7 "vmax_1_index" "candidate_vmax_5_index" 0 96 := by
    intro i inside
    rw [origResult6,result7]
    simpa only [Nat.zero_add] using pair6_7 rest 320 96 ref.s5 s6 i inside (by omega) inside read7_34
  obtain ⟨s8,t8⟩ := stepCandidate8 rest b fit s7
  have read8_47 : Corresponds ref.s6 s7 "vto_copy_1" "candidate_vto_copy_6" 0 98304 := by
    intro i inside
    rw [ref.step6.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      t7.frame "candidate_vto_copy_6" i (Or.inl (by decide))]
    exact read7_34 i inside
  have read8_51 : Corresponds ref.s6 s7 "vmax_1_value" "candidate_vmax_5_value" 0 96 := by
    intro i inside
    rw [ref.step6.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      t7.frame "candidate_vmax_5_value" i (Or.inl (by decide))]
    exact equal6 i inside
  have result8 : s8=(runCandidate8 rest 98304 s7).val :=
    resultOfRun t8 (by rw [←widthCandidate8_exact]; exact (runCandidate8 rest 98304 s7).property)
  have origResult7 : ref.s7=(runOriginal7 rest 327680 ref.s6).val :=
    resultOfRun ref.step7 (by rw [←widthOriginal7_exact]; exact (runOriginal7 rest 327680 ref.s6).property)
  have equal8 : Corresponds ref.s7 s8 "vsub" "candidate_vsub_12" 0 98304 := by
    intro i inside
    rw [origResult7,result8]
    simpa only [Nat.zero_add] using pair7_8 rest 327680 98304 ref.s6 s7 i inside (by omega) inside read8_47 read8_51
  obtain ⟨s9,t9⟩ := stepCandidate9 rest b fit s8
  have result9 : s9=(runCandidate9 rest 98304 s8).val :=
    resultOfRun t9 (by rw [←widthCandidate9_exact]; exact (runCandidate9 rest 98304 s8).property)
  have origResult8 : ref.s8=(runOriginal8 rest 327680 ref.s7).val :=
    resultOfRun ref.step8 (by rw [←widthOriginal8_exact]; exact (runOriginal8 rest 327680 ref.s7).property)
  have equal9 : Corresponds ref.s8 s9 "vexp" "candidate_vexp_4" 0 98304 := by
    intro i inside
    rw [origResult8,result9]
    simpa only [Nat.zero_add] using pair8_9 rest 327680 98304 ref.s7 s8 i inside (by omega) inside equal8
  obtain ⟨s10,t10⟩ := stepCandidate10 rest b fit s9
  have result10 : s10=(runCandidate10 rest 96 s9).val :=
    resultOfRun t10 (by rw [←widthCandidate10_exact]; exact (runCandidate10 rest 96 s9).property)
  have origResult9 : ref.s9=(runOriginal9 rest 320 ref.s8).val :=
    resultOfRun ref.step9 (by rw [←widthOriginal9_exact]; exact (runOriginal9 rest 320 ref.s8).property)
  have equal10 : Corresponds ref.s9 s10 "vsum_1" "candidate_vsum_10" 0 96 := by
    intro i inside
    rw [origResult9,result10]
    simpa only [Nat.zero_add] using pair9_10 rest 320 96 ref.s8 s9 i inside (by omega) inside equal9
  obtain ⟨s11,t11⟩ := stepCandidate11 rest b fit s10
  obtain ⟨s12,t12⟩ := stepCandidate12 rest b fit s11
  obtain ⟨s13,t13⟩ := stepCandidate13 rest b fit s12
  obtain ⟨s14,t14⟩ := stepCandidate14 rest b fit s13
  obtain ⟨s15,t15⟩ := stepCandidate15 rest b fit s14
  obtain ⟨s16,t16⟩ := stepCandidate16 rest b fit s15
  obtain ⟨s17,t17⟩ := stepCandidate17 rest b fit s16
  obtain ⟨s18,t18⟩ := stepCandidate18 rest b fit s17
  obtain ⟨s19,t19⟩ := stepCandidate19 rest b fit s18
  have result19 : s19=(runCandidate19 rest 1 s18).val :=
    resultOfRun t19 (by rw [←widthCandidate19_exact]; exact (runCandidate19 rest 1 s18).property)
  have scalarValue : s18.mem "candidate_vto_copy_5" 0 = upstreamWord rest seed := by
    rw [t18.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t17.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t16.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t15.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t14.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t13.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t12.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t11.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t10.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t9.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t8.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t7.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t6.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t5.frame "candidate_vto_copy_5" 0 (Or.inl (by decide)),
      t4.frame "candidate_vto_copy_5" 0 (Or.inl (by decide))]
    exact roots.upstream
  have narrow19 : s19.mem "candidate_vmul_7" 0 = upstreamWord rest seed := by
    rw [result19]
    exact copyScaledUpstream19 rest 1 s18 ((seed.mem "input1" 0).read .bf16) scalarValue
  have upstreamEq : Corresponds ref.s10 s19 "vto_copy_2" "candidate_vmul_7" 0 1 := by
    intro i inside
    have zero : i=0 := by omega
    subst i
    simpa only [Nat.zero_add,reference_upstream] using narrow19.symm
  obtain ⟨s20,t20⟩ := stepCandidate20 rest b fit s19
  have read20_104 : Corresponds ref.s10 s19 "vto_copy" "candidate_vto_copy" 0 320 := by
    intro i inside
    rw [ref.step10.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step9.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step8.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step7.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step6.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step5.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step4.frame "vto_copy" (0+i) (Or.inl (by decide)),
      ref.step3.frame "vto_copy" (0+i) (Or.inl (by decide)),
      t19.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t18.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t17.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t16.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t15.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t14.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t13.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t12.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t11.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t10.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t9.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t8.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t7.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t6.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t5.frame "candidate_vto_copy" i (Or.inl (by decide)),
      t4.frame "candidate_vto_copy" i (Or.inl (by decide))]
    exact roots.mask i inside
  have result20 : s20=(runCandidate20 rest 96 s19).val :=
    resultOfRun t20 (by rw [←widthCandidate20_exact]; exact (runCandidate20 rest 96 s19).property)
  have origResult11 : ref.s11=(runOriginal11 rest 320 ref.s10).val :=
    resultOfRun ref.step11 (by rw [←widthOriginal11_exact]; exact (runOriginal11 rest 320 ref.s10).property)
  have equal20 : Corresponds ref.s11 s20 "vmul_2" "candidate_vmul_8" 0 96 := by
    intro i inside
    rw [origResult11,result20]
    simpa only [Nat.zero_add] using pair11_20 rest 320 96 ref.s10 s19 i inside (by omega) inside upstreamEq read20_104
  obtain ⟨s21,t21⟩ := stepCandidate21 rest b fit s20
  have result21 : s21=(runCandidate21 rest 96 s20).val :=
    resultOfRun t21 (by rw [←widthCandidate21_exact]; exact (runCandidate21 rest 96 s20).property)
  have origResult12 : ref.s12=(runOriginal12 rest 320 ref.s11).val :=
    resultOfRun ref.step12 (by rw [←widthOriginal12_exact]; exact (runOriginal12 rest 320 ref.s11).property)
  have equal21 : Corresponds ref.s12 s21 "vneg_1" "candidate_vneg_5" 0 96 := by
    intro i inside
    rw [origResult12,result21]
    simpa only [Nat.zero_add] using pair12_21 rest 320 96 ref.s11 s20 i inside (by omega) inside equal20
  obtain ⟨s22,t22⟩ := stepCandidate22 rest b fit s21
  have result22 : s22=(runCandidate22 rest 96 s21).val :=
    resultOfRun t22 (by rw [←widthCandidate22_exact]; exact (runCandidate22 rest 96 s21).property)
  have origResult13 : ref.s13=(runOriginal13 rest 320 ref.s12).val :=
    resultOfRun ref.step13 (by rw [←widthOriginal13_exact]; exact (runOriginal13 rest 320 ref.s12).property)
  have equal22 : Corresponds ref.s13 s22 "vneg_2" "candidate_vneg_6" 0 96 := by
    intro i inside
    rw [origResult13,result22]
    simpa only [Nat.zero_add] using pair13_22 rest 320 96 ref.s12 s21 i inside (by omega) inside equal21
  obtain ⟨s23,t23⟩ := stepCandidate23 rest b fit s22
  have read23_135 : Corresponds ref.s13 s22 "vto_copy_1" "candidate_vto_copy_6" 0 98304 := by
    intro i inside
    rw [ref.step13.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      ref.step12.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      ref.step11.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      ref.step10.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      ref.step9.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      ref.step8.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      ref.step7.frame "vto_copy_1" (0+i) (Or.inl (by decide)),
      t22.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t21.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t20.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t19.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t18.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t17.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t16.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t15.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t14.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t13.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t12.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t11.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t10.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t9.frame "candidate_vto_copy_6" i (Or.inl (by decide)),
      t8.frame "candidate_vto_copy_6" i (Or.inl (by decide))]
    exact read8_47 i inside
  have read23_139 : Corresponds ref.s13 s22 "vmax_1_value" "candidate_vmax_5_value" 0 96 := by
    intro i inside
    rw [ref.step13.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      ref.step12.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      ref.step11.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      ref.step10.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      ref.step9.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      ref.step8.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      ref.step7.frame "vmax_1_value" (0+i) (Or.inl (by decide)),
      t22.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t21.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t20.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t19.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t18.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t17.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t16.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t15.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t14.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t13.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t12.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t11.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t10.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t9.frame "candidate_vmax_5_value" i (Or.inl (by decide)),
      t8.frame "candidate_vmax_5_value" i (Or.inl (by decide))]
    exact read8_51 i inside
  have result23 : s23=(runCandidate23 rest 98304 s22).val :=
    resultOfRun t23 (by rw [←widthCandidate23_exact]; exact (runCandidate23 rest 98304 s22).property)
  have origResult14 : ref.s14=(runOriginal14 rest 327680 ref.s13).val :=
    resultOfRun ref.step14 (by rw [←widthOriginal14_exact]; exact (runOriginal14 rest 327680 ref.s13).property)
  have equal23 : Corresponds ref.s14 s23 "vsub_3" "candidate_vsub_15" 0 98304 := by
    intro i inside
    rw [origResult14,result23]
    simpa only [Nat.zero_add] using pair14_23 rest 327680 98304 ref.s13 s22 i inside (by omega) inside read23_135 read23_139
  obtain ⟨s24,t24⟩ := stepCandidate24 rest b fit s23
  have result24 : s24=(runCandidate24 rest 98304 s23).val :=
    resultOfRun t24 (by rw [←widthCandidate24_exact]; exact (runCandidate24 rest 98304 s23).property)
  have origResult15 : ref.s15=(runOriginal15 rest 327680 ref.s14).val :=
    resultOfRun ref.step15 (by rw [←widthOriginal15_exact]; exact (runOriginal15 rest 327680 ref.s14).property)
  have equal24 : Corresponds ref.s15 s24 "vexp_1" "candidate_vexp_5" 0 98304 := by
    intro i inside
    rw [origResult15,result24]
    simpa only [Nat.zero_add] using pair15_24 rest 327680 98304 ref.s14 s23 i inside (by omega) inside equal23
  obtain ⟨s25,t25⟩ := stepCandidate25 rest b fit s24
  have read25_161 : Corresponds ref.s15 s24 "vneg_2" "candidate_vneg_6" 0 96 := by
    intro i inside
    rw [ref.step15.frame "vneg_2" (0+i) (Or.inl (by decide)),
      ref.step14.frame "vneg_2" (0+i) (Or.inl (by decide)),
      t24.frame "candidate_vneg_6" i (Or.inl (by decide)),
      t23.frame "candidate_vneg_6" i (Or.inl (by decide))]
    exact equal22 i inside
  have read25_165 : Corresponds ref.s15 s24 "vsum_1" "candidate_vsum_10" 0 96 := by
    intro i inside
    rw [ref.step15.frame "vsum_1" (0+i) (Or.inl (by decide)),
      ref.step14.frame "vsum_1" (0+i) (Or.inl (by decide)),
      ref.step13.frame "vsum_1" (0+i) (Or.inl (by decide)),
      ref.step12.frame "vsum_1" (0+i) (Or.inl (by decide)),
      ref.step11.frame "vsum_1" (0+i) (Or.inl (by decide)),
      ref.step10.frame "vsum_1" (0+i) (Or.inl (by decide)),
      t24.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t23.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t22.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t21.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t20.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t19.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t18.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t17.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t16.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t15.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t14.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t13.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t12.frame "candidate_vsum_10" i (Or.inl (by decide)),
      t11.frame "candidate_vsum_10" i (Or.inl (by decide))]
    exact equal10 i inside
  have result25 : s25=(runCandidate25 rest 96 s24).val :=
    resultOfRun t25 (by rw [←widthCandidate25_exact]; exact (runCandidate25 rest 96 s24).property)
  have origResult16 : ref.s16=(runOriginal16 rest 320 ref.s15).val :=
    resultOfRun ref.step16 (by rw [←widthOriginal16_exact]; exact (runOriginal16 rest 320 ref.s15).property)
  have equal25 : Corresponds ref.s16 s25 "vdiv" "candidate_vdiv" 0 96 := by
    intro i inside
    rw [origResult16,result25]
    simpa only [Nat.zero_add] using pair16_25 rest 320 96 ref.s15 s24 i inside (by omega) inside read25_161 read25_165
  obtain ⟨s26,t26⟩ := stepCandidate26 rest b fit s25
  have read26_178 : Corresponds ref.s16 s25 "vexp_1" "candidate_vexp_5" 0 98304 := by
    intro i inside
    rw [ref.step16.frame "vexp_1" (0+i) (Or.inl (by decide)),
      t25.frame "candidate_vexp_5" i (Or.inl (by decide))]
    exact equal24 i inside
  have result26 : s26=(runCandidate26 rest 98304 s25).val :=
    resultOfRun t26 (by rw [←widthCandidate26_exact]; exact (runCandidate26 rest 98304 s25).property)
  have origResult17 : ref.s17=(runOriginal17 rest 327680 ref.s16).val :=
    resultOfRun ref.step17 (by rw [←widthOriginal17_exact]; exact (runOriginal17 rest 327680 ref.s16).property)
  have equal26 : Corresponds ref.s17 s26 "vmul_3" "candidate_vmul_9" 0 98304 := by
    intro i inside
    rw [origResult17,result26]
    simpa only [Nat.zero_add] using pair17_26 rest 327680 98304 ref.s16 s25 i inside (by omega) inside equal25 read26_178
  obtain ⟨s27,t27⟩ := stepCandidate27 rest b fit s26
  have result27 : s27=(runCandidate27 rest 98304 s26).val :=
    resultOfRun t27 (by rw [←widthCandidate27_exact]; exact (runCandidate27 rest 98304 s26).property)
  have origResult18 : ref.s18=(runOriginal18 rest 327680 ref.s17).val :=
    resultOfRun ref.step18 (by rw [←widthOriginal18_exact]; exact (runOriginal18 rest 327680 ref.s17).property)
  have equal27 : Corresponds ref.s18 s27 "vneg_3" "candidate_vneg_7" 0 98304 := by
    intro i inside
    rw [origResult18,result27]
    simpa only [Nat.zero_add] using pair18_27 rest 327680 98304 ref.s17 s26 i inside (by omega) inside equal26
  obtain ⟨s28,t28⟩ := stepCandidate28 rest b fit s27
  have result28 : s28=(runCandidate28 rest 96 s27).val :=
    resultOfRun t28 (by rw [←widthCandidate28_exact]; exact (runCandidate28 rest 96 s27).property)
  have origResult19 : ref.s19=(runOriginal19 rest 320 ref.s18).val :=
    resultOfRun ref.step19 (by rw [←widthOriginal19_exact]; exact (runOriginal19 rest 320 ref.s18).property)
  have equal28 : Corresponds ref.s19 s28 "vsum_4" "candidate_vsum_12" 0 96 := by
    intro i inside
    rw [origResult19,result28]
    simpa only [Nat.zero_add] using pair19_28 rest 320 96 ref.s18 s27 i inside (by omega) inside equal27
  obtain ⟨s29,t29⟩ := stepCandidate29 rest b fit s28
  have read29_209 : Corresponds ref.s19 s28 "vneg_2" "candidate_vneg_6" 0 96 := by
    intro i inside
    rw [ref.step19.frame "vneg_2" (0+i) (Or.inl (by decide)),
      ref.step18.frame "vneg_2" (0+i) (Or.inl (by decide)),
      ref.step17.frame "vneg_2" (0+i) (Or.inl (by decide)),
      ref.step16.frame "vneg_2" (0+i) (Or.inl (by decide)),
      t28.frame "candidate_vneg_6" i (Or.inl (by decide)),
      t27.frame "candidate_vneg_6" i (Or.inl (by decide)),
      t26.frame "candidate_vneg_6" i (Or.inl (by decide)),
      t25.frame "candidate_vneg_6" i (Or.inl (by decide))]
    exact read25_161 i inside
  have result29 : s29=(runCandidate29 rest 96 s28).val :=
    resultOfRun t29 (by rw [←widthCandidate29_exact]; exact (runCandidate29 rest 96 s28).property)
  have origResult20 : ref.s20=(runOriginal20 rest 320 ref.s19).val :=
    resultOfRun ref.step20 (by rw [←widthOriginal20_exact]; exact (runOriginal20 rest 320 ref.s19).property)
  have equal29 : Corresponds ref.s20 s29 "vadd" "candidate_vadd_4" 0 96 := by
    intro i inside
    rw [origResult20,result29]
    simpa only [Nat.zero_add] using pair20_29 rest 320 96 ref.s19 s28 i inside (by omega) inside read29_209 equal28
  obtain ⟨s30,t30⟩ := stepCandidate30 rest b fit s29
  have read30_222 : Corresponds ref.s20 s29 "vneg_3" "candidate_vneg_7" 0 98304 := by
    intro i inside
    rw [ref.step20.frame "vneg_3" (0+i) (Or.inl (by decide)),
      ref.step19.frame "vneg_3" (0+i) (Or.inl (by decide)),
      t29.frame "candidate_vneg_7" i (Or.inl (by decide)),
      t28.frame "candidate_vneg_7" i (Or.inl (by decide))]
    exact equal27 i inside
  have result30 : s30=(runCandidate30 rest 98304 s29).val :=
    resultOfRun t30 (by rw [←widthCandidate30_exact]; exact (runCandidate30 rest 98304 s29).property)
  have origResult21 : ref.s21=(runOriginal21 rest 327680 ref.s20).val :=
    resultOfRun ref.step21 (by rw [←widthOriginal21_exact]; exact (runOriginal21 rest 327680 ref.s20).property)
  have equal30 : Corresponds ref.s21 s30 "vneg_4" "candidate_vneg_8" 0 98304 := by
    intro i inside
    rw [origResult21,result30]
    simpa only [Nat.zero_add] using pair21_30 rest 327680 98304 ref.s20 s29 i inside (by omega) inside read30_222
  obtain ⟨s31,t31⟩ := stepCandidate31 rest b fit s30
  have read31_235 : Corresponds ref.s21 s30 "vneg_1" "candidate_vneg_5" 0 96 := by
    intro i inside
    rw [ref.step21.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step20.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step19.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step18.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step17.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step16.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step15.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step14.frame "vneg_1" (0+i) (Or.inl (by decide)),
      ref.step13.frame "vneg_1" (0+i) (Or.inl (by decide)),
      t30.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t29.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t28.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t27.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t26.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t25.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t24.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t23.frame "candidate_vneg_5" i (Or.inl (by decide)),
      t22.frame "candidate_vneg_5" i (Or.inl (by decide))]
    exact equal21 i inside
  have result31 : s31=(runCandidate31 rest 96 s30).val :=
    resultOfRun t31 (by rw [←widthCandidate31_exact]; exact (runCandidate31 rest 96 s30).property)
  have origResult22 : ref.s22=(runOriginal22 rest 320 ref.s21).val :=
    resultOfRun ref.step22 (by rw [←widthOriginal22_exact]; exact (runOriginal22 rest 320 ref.s21).property)
  have equal31 : Corresponds ref.s22 s31 "vscatter_add" "candidate_vscatter_add" 0 96 := by
    intro i inside
    rw [origResult22,result31]
    simpa only [Nat.zero_add] using pair22_31 rest 320 96 ref.s21 s30 i inside (by omega) inside read31_235
  obtain ⟨s32,t32⟩ := stepCandidate32 rest b fit s31
  have read32_248 : Corresponds ref.s22 s31 "vneg_4" "candidate_vneg_8" 0 98304 := by
    intro i inside
    rw [ref.step22.frame "vneg_4" (0+i) (Or.inl (by decide)),
      t31.frame "candidate_vneg_8" i (Or.inl (by decide))]
    exact equal30 i inside
  have read32_252 : Corresponds ref.s22 s31 "parameter1" "parameter1" 0 320 := by
    intro i inside
    rw [ref.step22.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step21.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step20.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step19.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step18.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step17.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step16.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step15.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step14.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step13.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step12.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step11.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step10.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step9.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step8.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step7.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step6.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step5.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step4.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step3.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step2.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step1.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step0.frame "parameter1" (0+i) (Or.inl (by decide)),
      t31.frame "parameter1" i (Or.inl (by decide)),
      t30.frame "parameter1" i (Or.inl (by decide)),
      t29.frame "parameter1" i (Or.inl (by decide)),
      t28.frame "parameter1" i (Or.inl (by decide)),
      t27.frame "parameter1" i (Or.inl (by decide)),
      t26.frame "parameter1" i (Or.inl (by decide)),
      t25.frame "parameter1" i (Or.inl (by decide)),
      t24.frame "parameter1" i (Or.inl (by decide)),
      t23.frame "parameter1" i (Or.inl (by decide)),
      t22.frame "parameter1" i (Or.inl (by decide)),
      t21.frame "parameter1" i (Or.inl (by decide)),
      t20.frame "parameter1" i (Or.inl (by decide)),
      t19.frame "parameter1" i (Or.inl (by decide)),
      t18.frame "parameter1" i (Or.inl (by decide)),
      t17.frame "parameter1" i (Or.inl (by decide)),
      t16.frame "parameter1" i (Or.inl (by decide)),
      t15.frame "parameter1" i (Or.inl (by decide)),
      t14.frame "parameter1" i (Or.inl (by decide)),
      t13.frame "parameter1" i (Or.inl (by decide)),
      t12.frame "parameter1" i (Or.inl (by decide)),
      t11.frame "parameter1" i (Or.inl (by decide)),
      t10.frame "parameter1" i (Or.inl (by decide)),
      t9.frame "parameter1" i (Or.inl (by decide)),
      t8.frame "parameter1" i (Or.inl (by decide)),
      t7.frame "parameter1" i (Or.inl (by decide)),
      t6.frame "parameter1" i (Or.inl (by decide)),
      t5.frame "parameter1" i (Or.inl (by decide)),
      t4.frame "parameter1" i (Or.inl (by decide))]
    exact inputLabels i inside
  have result32 : s32=(runCandidate32 rest 96 s31).val :=
    resultOfRun t32 (by rw [←widthCandidate32_exact]; exact (runCandidate32 rest 96 s31).property)
  have origResult23 : ref.s23=(runOriginal23 rest 320 ref.s22).val :=
    resultOfRun ref.step23 (by rw [←widthOriginal23_exact]; exact (runOriginal23 rest 320 ref.s22).property)
  have equal32 : Corresponds ref.s23 s32 "vgather_1" "candidate_vgather_5" 0 96 := by
    intro i inside
    have valid : 0 ≤ (ref.s22.mem "parameter1" (0+i)).read .int := by
      rw [ref.step22.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step21.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step20.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step19.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step18.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step17.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step16.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step15.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step14.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step13.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step12.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step11.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step10.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step9.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step8.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step7.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step6.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step5.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step4.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step3.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step2.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step1.frame "parameter1" (0+i) (Or.inl (by decide)),
        ref.step0.frame "parameter1" (0+i) (Or.inl (by decide))]
      exact admitted (0+i) (by omega)
    rw [origResult23,result32]
    simpa only [Nat.zero_add] using pair23_32 rest 320 96 ref.s22 s31 i inside (by omega) inside read32_252 read32_248 valid
  obtain ⟨s33,t33⟩ := stepCandidate33 rest b fit s32
  have read33_268 : Corresponds ref.s23 s32 "vscatter_add" "candidate_vscatter_add" 0 96 := by
    intro i inside
    rw [ref.step23.frame "vscatter_add" (0+i) (Or.inl (by decide)),
      t32.frame "candidate_vscatter_add" i (Or.inl (by decide))]
    exact equal31 i inside
  have result33 : s33=(runCandidate33 rest 96 s32).val :=
    resultOfRun t33 (by rw [←widthCandidate33_exact]; exact (runCandidate33 rest 96 s32).property)
  have origResult24 : ref.s24=(runOriginal24 rest 320 ref.s23).val :=
    resultOfRun ref.step24 (by rw [←widthOriginal24_exact]; exact (runOriginal24 rest 320 ref.s23).property)
  have equal33 : Corresponds ref.s24 s33 "vadd_1" "candidate_vadd_5" 0 96 := by
    intro i inside
    rw [origResult24,result33]
    simpa only [Nat.zero_add] using pair24_33 rest 320 96 ref.s23 s32 i inside (by omega) inside read33_268 equal32
  obtain ⟨s34,t34⟩ := stepCandidate34 rest b fit s33
  have read34_281 : Corresponds ref.s24 s33 "vneg_4" "candidate_vneg_8" 0 98304 := by
    intro i inside
    rw [ref.step24.frame "vneg_4" (0+i) (Or.inl (by decide)),
      ref.step23.frame "vneg_4" (0+i) (Or.inl (by decide)),
      t33.frame "candidate_vneg_8" i (Or.inl (by decide)),
      t32.frame "candidate_vneg_8" i (Or.inl (by decide))]
    exact read32_248 i inside
  have result34 : s34=(runCandidate34 rest 98304 s33).val :=
    resultOfRun t34 (by rw [←widthCandidate34_exact]; exact (runCandidate34 rest 98304 s33).property)
  have origResult25 : ref.s25=(runOriginal25 rest 327680 ref.s24).val :=
    resultOfRun ref.step25 (by rw [←widthOriginal25_exact]; exact (runOriginal25 rest 327680 ref.s24).property)
  have equal34 : Corresponds ref.s25 s34 "vadd_2" "candidate_vadd_6" 0 98304 := by
    intro i inside
    rw [origResult25,result34]
    simpa only [Nat.zero_add] using pair25_34 rest 327680 98304 ref.s24 s33 i inside (by omega) inside read34_281
  obtain ⟨s35,t35⟩ := stepCandidate35 rest b fit s34
  have read35_294 : Corresponds ref.s25 s34 "parameter1" "parameter1" 0 320 := by
    intro i inside
    rw [ref.step25.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step24.frame "parameter1" (0+i) (Or.inl (by decide)),
      ref.step23.frame "parameter1" (0+i) (Or.inl (by decide)),
      t34.frame "parameter1" i (Or.inl (by decide)),
      t33.frame "parameter1" i (Or.inl (by decide)),
      t32.frame "parameter1" i (Or.inl (by decide))]
    exact read32_252 i inside
  have read35_298 : Corresponds ref.s25 s34 "vadd_1" "candidate_vadd_5" 0 96 := by
    intro i inside
    rw [ref.step25.frame "vadd_1" (0+i) (Or.inl (by decide)),
      t34.frame "candidate_vadd_5" i (Or.inl (by decide))]
    exact equal33 i inside
  have result35 : s35=(runCandidate35 rest 98304 s34).val :=
    resultOfRun t35 (by rw [←widthCandidate35_exact]; exact (runCandidate35 rest 98304 s34).property)
  have origResult26 : ref.s26=(runOriginal26 rest 327680 ref.s25).val :=
    resultOfRun ref.step26 (by rw [←widthOriginal26_exact]; exact (runOriginal26 rest 327680 ref.s25).property)
  have equal35 : Corresponds ref.s26 s35 "vscatter" "candidate_vscatter" 0 98304 := by
    intro i inside
    rw [origResult26,result35]
    simpa only [Nat.zero_add] using pair26_35 rest 327680 98304 ref.s25 s34 i inside (by omega) inside equal34 read35_294 read35_298
  obtain ⟨s36,t36⟩ := stepCandidate36 rest b fit s35
  have read36_311 : Corresponds ref.s26 s35 "vmax_1_index" "candidate_vmax_5_index" 0 96 := by
    intro i inside
    rw [ref.step26.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step25.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step24.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step23.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step22.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step21.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step20.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step19.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step18.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step17.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step16.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step15.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step14.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step13.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step12.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step11.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step10.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step9.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step8.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step7.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      t35.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t34.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t33.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t32.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t31.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t30.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t29.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t28.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t27.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t26.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t25.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t24.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t23.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t22.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t21.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t20.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t19.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t18.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t17.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t16.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t15.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t14.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t13.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t12.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t11.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t10.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t9.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t8.frame "candidate_vmax_5_index" i (Or.inl (by decide))]
    exact equal7 i inside
  have result36 : s36=(runCandidate36 rest 96 s35).val :=
    resultOfRun t36 (by rw [←widthCandidate36_exact]; exact (runCandidate36 rest 96 s35).property)
  have origResult27 : ref.s27=(runOriginal27 rest 320 ref.s26).val :=
    resultOfRun ref.step27 (by rw [←widthOriginal27_exact]; exact (runOriginal27 rest 320 ref.s26).property)
  have equal36 : Corresponds ref.s27 s36 "vgather_2" "candidate_vgather_6" 0 96 := by
    intro i inside
    have valid : 0 ≤ (ref.s26.mem "vmax_1_index" (0+i)).read .int := by
      rw [ref.step26.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step25.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step24.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step23.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step22.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step21.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step20.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step19.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step18.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step17.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step16.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step15.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step14.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step13.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step12.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step11.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step10.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step9.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step8.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
        ref.step7.frame "vmax_1_index" (0+i) (Or.inl (by decide)),refArgmax]
      exact chosen_index rest 320 ref.s5 (0+i) (by omega)
    rw [origResult27,result36]
    simpa only [Nat.zero_add] using pair27_36 rest 320 96 ref.s26 s35 i inside (by omega) inside read36_311 equal35 valid
  obtain ⟨s37,t37⟩ := stepCandidate37 rest b fit s36
  have read37_327 : Corresponds ref.s27 s36 "vadd" "candidate_vadd_4" 0 96 := by
    intro i inside
    rw [ref.step27.frame "vadd" (0+i) (Or.inl (by decide)),
      ref.step26.frame "vadd" (0+i) (Or.inl (by decide)),
      ref.step25.frame "vadd" (0+i) (Or.inl (by decide)),
      ref.step24.frame "vadd" (0+i) (Or.inl (by decide)),
      ref.step23.frame "vadd" (0+i) (Or.inl (by decide)),
      ref.step22.frame "vadd" (0+i) (Or.inl (by decide)),
      ref.step21.frame "vadd" (0+i) (Or.inl (by decide)),
      t36.frame "candidate_vadd_4" i (Or.inl (by decide)),
      t35.frame "candidate_vadd_4" i (Or.inl (by decide)),
      t34.frame "candidate_vadd_4" i (Or.inl (by decide)),
      t33.frame "candidate_vadd_4" i (Or.inl (by decide)),
      t32.frame "candidate_vadd_4" i (Or.inl (by decide)),
      t31.frame "candidate_vadd_4" i (Or.inl (by decide)),
      t30.frame "candidate_vadd_4" i (Or.inl (by decide))]
    exact equal29 i inside
  have result37 : s37=(runCandidate37 rest 96 s36).val :=
    resultOfRun t37 (by rw [←widthCandidate37_exact]; exact (runCandidate37 rest 96 s36).property)
  have origResult28 : ref.s28=(runOriginal28 rest 320 ref.s27).val :=
    resultOfRun ref.step28 (by rw [←widthOriginal28_exact]; exact (runOriginal28 rest 320 ref.s27).property)
  have equal37 : Corresponds ref.s28 s37 "vadd_3" "candidate_vadd_7" 0 96 := by
    intro i inside
    rw [origResult28,result37]
    simpa only [Nat.zero_add] using pair28_37 rest 320 96 ref.s27 s36 i inside (by omega) inside equal36 read37_327
  obtain ⟨s38,t38⟩ := stepCandidate38 rest b fit s37
  have read38_340 : Corresponds ref.s28 s37 "vscatter" "candidate_vscatter" 0 98304 := by
    intro i inside
    rw [ref.step28.frame "vscatter" (0+i) (Or.inl (by decide)),
      ref.step27.frame "vscatter" (0+i) (Or.inl (by decide)),
      t37.frame "candidate_vscatter" i (Or.inl (by decide)),
      t36.frame "candidate_vscatter" i (Or.inl (by decide))]
    exact equal35 i inside
  have result38 : s38=(runCandidate38 rest 98304 s37).val :=
    resultOfRun t38 (by rw [←widthCandidate38_exact]; exact (runCandidate38 rest 98304 s37).property)
  have origResult29 : ref.s29=(runOriginal29 rest 327680 ref.s28).val :=
    resultOfRun ref.step29 (by rw [←widthOriginal29_exact]; exact (runOriginal29 rest 327680 ref.s28).property)
  have equal38 : Corresponds ref.s29 s38 "vadd_4" "candidate_vadd_8" 0 98304 := by
    intro i inside
    rw [origResult29,result38]
    simpa only [Nat.zero_add] using pair29_38 rest 327680 98304 ref.s28 s37 i inside (by omega) inside read38_340
  obtain ⟨s39,t39⟩ := stepCandidate39 rest b fit s38
  have read39_353 : Corresponds ref.s29 s38 "vmax_1_index" "candidate_vmax_5_index" 0 96 := by
    intro i inside
    rw [ref.step29.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step28.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      ref.step27.frame "vmax_1_index" (0+i) (Or.inl (by decide)),
      t38.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t37.frame "candidate_vmax_5_index" i (Or.inl (by decide)),
      t36.frame "candidate_vmax_5_index" i (Or.inl (by decide))]
    exact read36_311 i inside
  have read39_357 : Corresponds ref.s29 s38 "vadd_3" "candidate_vadd_7" 0 96 := by
    intro i inside
    rw [ref.step29.frame "vadd_3" (0+i) (Or.inl (by decide)),
      t38.frame "candidate_vadd_7" i (Or.inl (by decide))]
    exact equal37 i inside
  have result39 : s39=(runCandidate39 rest 98304 s38).val :=
    resultOfRun t39 (by rw [←widthCandidate39_exact]; exact (runCandidate39 rest 98304 s38).property)
  have origResult30 : ref.s30=(runOriginal30 rest 327680 ref.s29).val :=
    resultOfRun ref.step30 (by rw [←widthOriginal30_exact]; exact (runOriginal30 rest 327680 ref.s29).property)
  have equal39 : Corresponds ref.s30 s39 "vscatter_1" "candidate_vscatter_1" 0 98304 := by
    intro i inside
    rw [origResult30,result39]
    simpa only [Nat.zero_add] using pair30_39 rest 327680 98304 ref.s29 s38 i inside (by omega) inside equal38 read39_353 read39_357
  obtain ⟨s40,t40⟩ := stepCandidate40 rest b fit s39
  have result40 : s40=(runCandidate40 rest 98304 s39).val :=
    resultOfRun t40 (by rw [←widthCandidate40_exact]; exact (runCandidate40 rest 98304 s39).property)
  have origResult31 : ref.s31=(runOriginal31 rest 327680 ref.s30).val :=
    resultOfRun ref.step31 (by rw [←widthOriginal31_exact]; exact (runOriginal31 rest 327680 ref.s30).property)
  have equal40 : Corresponds ref.s31 s40 "vto_copy_3" "candidate_vto_copy_7" 0 98304 := by
    intro i inside
    rw [origResult31,result40]
    simpa only [Nat.zero_add] using pair31_40 rest 327680 98304 ref.s30 s39 i inside (by omega) inside equal39
  let s41 := resultCandidate41At rest 96 64 s40
  have t41 := matrixStepCandidate41 rest b fit s40
  have read41_380 : Corresponds ref.s31 s40 "vmul" "candidate_vmul" 0 65536 := by
    intro i inside
    rw [ref.step31.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step30.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step29.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step28.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step27.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step26.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step25.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step24.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step23.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step22.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step21.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step20.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step19.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step18.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step17.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step16.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step15.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step14.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step13.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step12.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step11.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step10.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step9.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step8.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step7.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step6.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step5.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step4.frame "vmul" (0+i) (Or.inl (by decide)),
      ref.step3.frame "vmul" (0+i) (Or.inl (by decide)),
      t40.frame "candidate_vmul" i (Or.inl (by decide)),
      t39.frame "candidate_vmul" i (Or.inl (by decide)),
      t38.frame "candidate_vmul" i (Or.inl (by decide)),
      t37.frame "candidate_vmul" i (Or.inl (by decide)),
      t36.frame "candidate_vmul" i (Or.inl (by decide)),
      t35.frame "candidate_vmul" i (Or.inl (by decide)),
      t34.frame "candidate_vmul" i (Or.inl (by decide)),
      t33.frame "candidate_vmul" i (Or.inl (by decide)),
      t32.frame "candidate_vmul" i (Or.inl (by decide)),
      t31.frame "candidate_vmul" i (Or.inl (by decide)),
      t30.frame "candidate_vmul" i (Or.inl (by decide)),
      t29.frame "candidate_vmul" i (Or.inl (by decide)),
      t28.frame "candidate_vmul" i (Or.inl (by decide)),
      t27.frame "candidate_vmul" i (Or.inl (by decide)),
      t26.frame "candidate_vmul" i (Or.inl (by decide)),
      t25.frame "candidate_vmul" i (Or.inl (by decide)),
      t24.frame "candidate_vmul" i (Or.inl (by decide)),
      t23.frame "candidate_vmul" i (Or.inl (by decide)),
      t22.frame "candidate_vmul" i (Or.inl (by decide)),
      t21.frame "candidate_vmul" i (Or.inl (by decide)),
      t20.frame "candidate_vmul" i (Or.inl (by decide)),
      t19.frame "candidate_vmul" i (Or.inl (by decide)),
      t18.frame "candidate_vmul" i (Or.inl (by decide)),
      t17.frame "candidate_vmul" i (Or.inl (by decide)),
      t16.frame "candidate_vmul" i (Or.inl (by decide)),
      t15.frame "candidate_vmul" i (Or.inl (by decide)),
      t14.frame "candidate_vmul" i (Or.inl (by decide)),
      t13.frame "candidate_vmul" i (Or.inl (by decide)),
      t12.frame "candidate_vmul" i (Or.inl (by decide)),
      t11.frame "candidate_vmul" i (Or.inl (by decide)),
      t10.frame "candidate_vmul" i (Or.inl (by decide)),
      t9.frame "candidate_vmul" i (Or.inl (by decide)),
      t8.frame "candidate_vmul" i (Or.inl (by decide)),
      t7.frame "candidate_vmul" i (Or.inl (by decide)),
      t6.frame "candidate_vmul" i (Or.inl (by decide)),
      t5.frame "candidate_vmul" i (Or.inl (by decide)),
      t4.frame "candidate_vmul" i (Or.inl (by decide))]
    exact read4_10 i inside
  have equal41 := pairMatrixResult32_41 rest b fit ref.s31 s40 ref.s32 s41 ref.step32 rfl equal40 read41_380
  obtain ⟨s42,t42⟩ := stepCandidate42 rest b fit s41
  have result42 : s42=(runCandidate42 rest 20480 s41).val :=
    resultOfRun t42 (by rw [←widthCandidate42_exact]; exact (runCandidate42 rest 20480 s41).property)
  have outAgrees : BF16Corresponds ref.s32 s42 "vmm_1" "candidate_vslice_scatter" 6144 := by
    intro i lane
    rw [result42]
    exact sliceWrite42 rest 20480 ref.s32 s41 i (by omega) lane equal41
  have outside : ∀ r i, FrameOutside writes0 r i → s42.mem r i=s.mem r i := by
    intro r i ext
    rw [t42.frame r i (ext ("candidate_vslice_scatter",20480) (by decide)),
      t41.frame r i (ext ("candidate_vmm_5",6144) (by decide)),
      t40.frame r i (ext ("candidate_vto_copy_7",98304) (by decide)),
      t39.frame r i (ext ("candidate_vscatter_1",98304) (by decide)),
      t38.frame r i (ext ("candidate_vadd_8",98304) (by decide)),
      t37.frame r i (ext ("candidate_vadd_7",96) (by decide)),
      t36.frame r i (ext ("candidate_vgather_6",96) (by decide)),
      t35.frame r i (ext ("candidate_vscatter",98304) (by decide)),
      t34.frame r i (ext ("candidate_vadd_6",98304) (by decide)),
      t33.frame r i (ext ("candidate_vadd_5",96) (by decide)),
      t32.frame r i (ext ("candidate_vgather_5",96) (by decide)),
      t31.frame r i (ext ("candidate_vscatter_add",96) (by decide)),
      t30.frame r i (ext ("candidate_vneg_8",98304) (by decide)),
      t29.frame r i (ext ("candidate_vadd_4",96) (by decide)),
      t28.frame r i (ext ("candidate_vsum_12",96) (by decide)),
      t27.frame r i (ext ("candidate_vneg_7",98304) (by decide)),
      t26.frame r i (ext ("candidate_vmul_9",98304) (by decide)),
      t25.frame r i (ext ("candidate_vdiv",96) (by decide)),
      t24.frame r i (ext ("candidate_vexp_5",98304) (by decide)),
      t23.frame r i (ext ("candidate_vsub_15",98304) (by decide)),
      t22.frame r i (ext ("candidate_vneg_6",96) (by decide)),
      t21.frame r i (ext ("candidate_vneg_5",96) (by decide)),
      t20.frame r i (ext ("candidate_vmul_8",96) (by decide)),
      t19.frame r i (ext ("candidate_vmul_7",1) (by decide)),
      t18.frame r i (ext ("candidate_vmul_6",1) (by decide)),
      t17.frame r i (ext ("candidate_vsum_11",1) (by decide)),
      t16.frame r i (ext ("candidate_vmul_5",96) (by decide)),
      t15.frame r i (ext ("candidate_vneg_4",96) (by decide)),
      t14.frame r i (ext ("candidate_vsub_14",96) (by decide)),
      t13.frame r i (ext ("candidate_vsub_13",96) (by decide)),
      t12.frame r i (ext ("candidate_vgather_4",96) (by decide)),
      t11.frame r i (ext ("candidate_vlog_4",96) (by decide)),
      t10.frame r i (ext ("candidate_vsum_10",96) (by decide)),
      t9.frame r i (ext ("candidate_vexp_4",98304) (by decide)),
      t8.frame r i (ext ("candidate_vsub_12",98304) (by decide)),
      t7.frame r i (ext ("candidate_vmax_5_index",96) (by decide)),
      t6.frame r i (ext ("candidate_vmax_5_value",96) (by decide)),
      t5.frame r i (ext ("candidate_vto_copy_6",98304) (by decide)),
      t4.frame r i (ext ("candidate_vmm_4",98304) (by decide))]
  refine ⟨s42,t4.trace.concat (t5.trace.concat (t6.trace.concat (t7.trace.concat (t8.trace.concat (t9.trace.concat (t10.trace.concat (t11.trace.concat (t12.trace.concat (t13.trace.concat (t14.trace.concat (t15.trace.concat (t16.trace.concat (t17.trace.concat (t18.trace.concat (t19.trace.concat (t20.trace.concat (t21.trace.concat (t22.trace.concat (t23.trace.concat (t24.trace.concat (t25.trace.concat (t26.trace.concat (t27.trace.concat (t28.trace.concat (t29.trace.concat (t30.trace.concat (t31.trace.concat (t32.trace.concat (t33.trace.concat (t34.trace.concat (t35.trace.concat (t36.trace.concat (t37.trace.concat (t38.trace.concat (t39.trace.concat (t40.trace.concat (t41.trace.concat (t42.trace)))))))))))))))))))))))))))))))))))))),outAgrees,outside,?_⟩
  constructor
  · intro j
    rw [outside "input0" j (by simp [FrameOutside,writes0])]
    exact roots.matrix j
  · intro j
    rw [outside "parameter1" j (by simp [FrameOutside,writes0])]
    exact roots.labels j
  · intro j inside
    rw [outside "candidate_vmul" j (by simp [FrameOutside,writes0])]
    exact roots.weights j inside
  · intro j inside
    rw [outside "candidate_vto_copy" j (by simp [FrameOutside,writes0])]
    exact roots.mask j inside
  · rw [outside "candidate_vto_copy_5" 0 (by simp [FrameOutside,writes0])]
    exact roots.upstream

#axiomsClean chunk0
end
end VeriTile.Triton.FP.ChunkedLM.DX

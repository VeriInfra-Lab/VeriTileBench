import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Dense0
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Dense1
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Dense2
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Dense3
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Dense4
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Dense5
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Loop7
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Loop6
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Loop10
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Scatter
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail0
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail1
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Routes

namespace VeriTile.Triton.FP.FusedDMergingPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.PermuteProbabilityPair (model signedRemainder)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open VeriTile.Triton.FP.PermuteProbabilityPair (executeRank0 executeRank1 scatter2Execution)

structure Caps (b : RegionName→Nat) : Prop where
  parameter0 : 32768≤b "parameter0"
  parameter1 : 524288≤b "parameter1"
  input0 : 524288≤b "input0"
  out : 32768≤b "out"
  vtopk_value : 1536≤b "candidate_vtopk_value"
  vtopk_index : 1536≤b "candidate_vtopk_index"
  vscatter : 32768≤b "candidate_vscatter"
  vto_copy_1 : 32768≤b "candidate_vto_copy_1"
  vto_copy_2 : 32768≤b "candidate_vto_copy_2"
  vto_copy_3 : 32768≤b "candidate_vto_copy_3"
  vsum_2 : 128≤b "candidate_vsum_2"
  vcumsum : 128≤b "candidate_vcumsum"
  vsub : 128≤b "candidate_vsub"
  vto_copy_4 : 32768≤b "candidate_vto_copy_4"
  vcumsum_1 : 32768≤b "candidate_vcumsum_1"
  vsub_1 : 32768≤b "candidate_vsub_1"
  vadd : 32768≤b "candidate_vadd"
  vwhere : 32768≤b "candidate_vwhere"
  vwhere_1 : 32768≤b "candidate_vwhere_1"
  vwhere_2 : 67108864≤b "candidate_vwhere_2"
  vscatter_add : 3147776≤b "candidate_vscatter_add"
  vge : 32768≤b "candidate_vge"
  vclamp_min : 32768≤b "candidate_vclamp_min"
  vindex : 67108864≤b "candidate_vindex"
  vto_copy_5 : 67108864≤b "candidate_vto_copy_5"
  vwhere_3 : 67108864≤b "candidate_vwhere_3"
  vto_copy_8 : 524288≤b "candidate_vto_copy_8"
  vto_copy_9 : 524288≤b "candidate_vto_copy_9"
  vmul_1 : 67108864≤b "candidate_vmul_1"
  vsum_4 : 32768≤b "candidate_vsum_4"
  vto_copy_10 : 32768≤b "candidate_vto_copy_10"

theorem executeDense3 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate3.surfaceBody s t := by
  simpa only [widthCandidate3_exact] using
    traceCandidate3At rest b 32768 s c.vscatter c.vto_copy_1

theorem executeDense4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate4.surfaceBody s t := by
  simpa only [widthCandidate4_exact] using
    traceCandidate4At rest b 32768 s c.vto_copy_1 c.vto_copy_2

theorem executeDense5 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate5.surfaceBody s t := by
  simpa only [widthCandidate5_exact] using
    traceCandidate5At rest b 32768 s c.vto_copy_2 c.vto_copy_3

theorem executeDense8 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate8.surfaceBody s t := by
  simpa only [widthCandidate8_exact] using
    traceCandidate8At rest b 128 s c.vcumsum c.vsum_2 (by decide) c.vsub

theorem executeDense9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate9.surfaceBody s t := by
  simpa only [widthCandidate9_exact] using
    traceCandidate9At rest b 32768 s c.vto_copy_2 c.vto_copy_4

theorem executeDense11 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate11.surfaceBody s t := by
  simpa only [widthCandidate11_exact] using
    traceCandidate11At rest b 32768 s c.vcumsum_1 c.vsub_1

theorem executeDense12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate12.surfaceBody s t := by
  simpa only [widthCandidate12_exact] using
    traceCandidate12At rest b 32768 s c.vsub_1 c.vsub c.vadd

theorem executeDense13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate13.surfaceBody s t := by
  simpa only [widthCandidate13_exact] using
    traceCandidate13At rest b 32768 s c.vto_copy_2 c.vadd c.vwhere

theorem executeDense14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate14.surfaceBody s t := by
  simpa only [widthCandidate14_exact] using
    traceCandidate14At rest b 32768 s c.vto_copy_2 c.vwhere c.vwhere_1

theorem executeDense15 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate15.surfaceBody s t := by
  simpa only [widthCandidate15_exact] using
    traceCandidate15At rest b 67108864 s c.vto_copy_2 c.parameter1 c.vwhere_2

theorem executeDense17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t := by
  simpa only [widthCandidate17_exact] using
    traceCandidate17At rest b 32768 s c.vwhere c.vge

theorem executeDense18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate18.surfaceBody s t := by
  simpa only [widthCandidate18_exact] using
    traceCandidate18At rest b 32768 s c.vwhere c.vclamp_min

theorem executeDense19 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate19.surfaceBody s t := by
  simpa only [widthCandidate19_exact] using
    traceCandidate19At rest b 67108864 s c.vclamp_min c.vscatter_add c.vindex

theorem executeDense20 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate20.surfaceBody s t := by
  simpa only [widthCandidate20_exact] using
    traceCandidate20At rest b 67108864 s c.vindex c.vto_copy_5

theorem executeDense21 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate21.surfaceBody s t := by
  simpa only [widthCandidate21_exact] using
    traceCandidate21At rest b 67108864 s c.vge c.vto_copy_5 c.vwhere_3

theorem executeDense22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate22.surfaceBody s t := by
  simpa only [widthCandidate22_exact] using
    traceCandidate22At rest b 524288 s c.input0 c.vto_copy_8

theorem executeDense23 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate23.surfaceBody s t := by
  simpa only [widthCandidate23_exact] using
    traceCandidate23At rest b 524288 s c.vto_copy_8 c.vto_copy_9

theorem executeDense24 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate24.surfaceBody s t := by
  simpa only [widthCandidate24_exact] using
    traceCandidate24At rest b 67108864 s c.vto_copy_9 c.vwhere_3 c.vmul_1

theorem executeDense25 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate25.surfaceBody s t := by
  simpa only [widthCandidate25_exact] using
    traceCandidate25At rest b 32768 s c.vmul_1 c.vsum_4

theorem executeDense26 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate26.surfaceBody s t := by
  simpa only [widthCandidate26_exact] using
    traceCandidate26At rest b 32768 s c.vsum_4 c.vto_copy_10

theorem executeDense27 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate27.surfaceBody s t := by
  simpa only [widthCandidate27_exact] using
    traceCandidate27At rest b 32768 s c.vto_copy_10 c.out

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_candidate (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs.Kernels.candidate.surfaceBody s t := by
  obtain ⟨s0,t0,_⟩ := executeRank0 rest s b c.parameter0 c.vtopk_value
  obtain ⟨s1,t1,_⟩ := executeRank1 rest s0 b c.parameter0 c.vtopk_index
  obtain ⟨s2,t2,_⟩ := scatter2Execution rest s1 b c.vtopk_index c.vscatter
  obtain ⟨s3,t3⟩ := executeDense3 rest b c s2
  obtain ⟨s4,t4⟩ := executeDense4 rest b c s3
  obtain ⟨s5,t5⟩ := executeDense5 rest b c s4
  obtain ⟨s6,t6,_⟩ := executeLoop6 rest s5 b c.vto_copy_3 c.vsum_2
  obtain ⟨s7,t7,_⟩ := executeLoop7 rest s6 b c.vsum_2 c.vcumsum
  obtain ⟨s8,t8⟩ := executeDense8 rest b c s7
  obtain ⟨s9,t9⟩ := executeDense9 rest b c s8
  obtain ⟨s10,t10,_⟩ := executeLoop10 rest s9 b c.vto_copy_4 c.vcumsum_1
  obtain ⟨s11,t11⟩ := executeDense11 rest b c s10
  obtain ⟨s12,t12⟩ := executeDense12 rest b c s11
  obtain ⟨s13,t13⟩ := executeDense13 rest b c s12
  obtain ⟨s14,t14⟩ := executeDense14 rest b c s13
  obtain ⟨s15,t15⟩ := executeDense15 rest b c s14
  obtain ⟨s16,t16⟩ := executeScatter rest s15 b c.vwhere_1 c.vwhere_2 c.vscatter_add
  obtain ⟨s17,t17⟩ := executeDense17 rest b c s16
  obtain ⟨s18,t18⟩ := executeDense18 rest b c s17
  obtain ⟨s19,t19⟩ := executeDense19 rest b c s18
  obtain ⟨s20,t20⟩ := executeDense20 rest b c s19
  obtain ⟨s21,t21⟩ := executeDense21 rest b c s20
  obtain ⟨s22,t22⟩ := executeDense22 rest b c s21
  obtain ⟨s23,t23⟩ := executeDense23 rest b c s22
  obtain ⟨s24,t24⟩ := executeDense24 rest b c s23
  obtain ⟨s25,t25⟩ := executeDense25 rest b c s24
  obtain ⟨s26,t26⟩ := executeDense26 rest b c s25
  obtain ⟨s27,t27⟩ := executeDense27 rest b c s26
  simp only [candidate_source,List.append_assoc]
  exact ⟨s27,t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10.concat (t11.concat (t12.concat (t13.concat (t14.concat (t15.concat (t16.concat (t17.concat (t18.concat (t19.concat (t20.concat (t21.concat (t22.concat (t23.concat (t24.concat (t25.concat (t26.concat (t27)))))))))))))))))))))))))))⟩

#axiomsClean execute_candidate
end
end VeriTile.Triton.FP.FusedDMergingPair

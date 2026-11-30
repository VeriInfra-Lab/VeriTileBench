import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Dense0
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Dense1
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Dense2
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Dense3
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Loop7
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Loop8
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Loop11
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail0
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail1
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Routes

namespace VeriTile.Triton.FP.FusedDProbsPair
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
  input0 : 1536≤b "input0"
  out : 32768≤b "out"
  vtopk_value : 1536≤b "candidate_vtopk_value"
  vtopk_index : 1536≤b "candidate_vtopk_index"
  vscatter : 32768≤b "candidate_vscatter"
  vto_copy_3 : 1536≤b "candidate_vto_copy_3"
  vto_copy_4 : 32768≤b "candidate_vto_copy_4"
  vto_copy_5 : 32768≤b "candidate_vto_copy_5"
  vto_copy_6 : 32768≤b "candidate_vto_copy_6"
  vsum_2 : 128≤b "candidate_vsum_2"
  vcumsum : 128≤b "candidate_vcumsum"
  vsub : 128≤b "candidate_vsub"
  vto_copy_7 : 32768≤b "candidate_vto_copy_7"
  vcumsum_1 : 32768≤b "candidate_vcumsum_1"
  vsub_1 : 32768≤b "candidate_vsub_1"
  vadd : 32768≤b "candidate_vadd"
  vwhere : 32768≤b "candidate_vwhere"
  vwhere_1 : 32768≤b "candidate_vwhere_1"
  vslice_backward : 1537≤b "candidate_vslice_backward"
  vgather : 32768≤b "candidate_vgather"
  vwhere_4 : 32768≤b "candidate_vwhere_4"

theorem executeDense3 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate3.surfaceBody s t := by
  simpa only [widthCandidate3_exact] using
    traceCandidate3At rest b 1536 s c.input0 (by decide) c.vto_copy_3

theorem executeDense4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate4.surfaceBody s t := by
  simpa only [widthCandidate4_exact] using
    traceCandidate4At rest b 32768 s c.vscatter c.vto_copy_4

theorem executeDense5 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate5.surfaceBody s t := by
  simpa only [widthCandidate5_exact] using
    traceCandidate5At rest b 32768 s c.vto_copy_4 c.vto_copy_5

theorem executeDense6 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate6.surfaceBody s t := by
  simpa only [widthCandidate6_exact] using
    traceCandidate6At rest b 32768 s c.vto_copy_5 c.vto_copy_6

theorem executeDense9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate9.surfaceBody s t := by
  simpa only [widthCandidate9_exact] using
    traceCandidate9At rest b 128 s c.vcumsum c.vsum_2 (by decide) c.vsub

theorem executeDense10 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate10.surfaceBody s t := by
  simpa only [widthCandidate10_exact] using
    traceCandidate10At rest b 32768 s c.vto_copy_5 c.vto_copy_7

theorem executeDense12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate12.surfaceBody s t := by
  simpa only [widthCandidate12_exact] using
    traceCandidate12At rest b 32768 s c.vcumsum_1 c.vsub_1

theorem executeDense13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate13.surfaceBody s t := by
  simpa only [widthCandidate13_exact] using
    traceCandidate13At rest b 32768 s c.vsub_1 c.vsub c.vadd

theorem executeDense14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate14.surfaceBody s t := by
  simpa only [widthCandidate14_exact] using
    traceCandidate14At rest b 32768 s c.vto_copy_5 c.vadd c.vwhere

theorem executeDense15 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate15.surfaceBody s t := by
  simpa only [widthCandidate15_exact] using
    traceCandidate15At rest b 32768 s c.vto_copy_5 c.vwhere c.vwhere_1

theorem executeDense16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate16.surfaceBody s t := by
  simpa only [widthCandidate16_exact] using
    traceCandidate16At rest b 1537 s c.vto_copy_3 c.vslice_backward

theorem executeDense17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t := by
  simpa only [widthCandidate17_exact] using
    traceCandidate17At rest b 32768 s c.vwhere_1 c.vslice_backward c.vgather

theorem executeDense18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate18.surfaceBody s t := by
  simpa only [widthCandidate18_exact] using
    traceCandidate18At rest b 32768 s c.vto_copy_5 c.vgather c.vwhere_4

theorem executeDense19 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate19.surfaceBody s t := by
  simpa only [widthCandidate19_exact] using
    traceCandidate19At rest b 32768 s c.vwhere_4 c.out

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_candidate (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute_dprobs.Kernels.candidate.surfaceBody s t := by
  obtain ⟨s0,t0,_⟩ := executeRank0 rest s b c.parameter0 c.vtopk_value
  obtain ⟨s1,t1,_⟩ := executeRank1 rest s0 b c.parameter0 c.vtopk_index
  obtain ⟨s2,t2,_⟩ := scatter2Execution rest s1 b c.vtopk_index c.vscatter
  obtain ⟨s3,t3⟩ := executeDense3 rest b c s2
  obtain ⟨s4,t4⟩ := executeDense4 rest b c s3
  obtain ⟨s5,t5⟩ := executeDense5 rest b c s4
  obtain ⟨s6,t6⟩ := executeDense6 rest b c s5
  obtain ⟨s7,t7,_⟩ := executeLoop7 rest s6 b c.vto_copy_6 c.vsum_2
  obtain ⟨s8,t8,_⟩ := executeLoop8 rest s7 b c.vsum_2 c.vcumsum
  obtain ⟨s9,t9⟩ := executeDense9 rest b c s8
  obtain ⟨s10,t10⟩ := executeDense10 rest b c s9
  obtain ⟨s11,t11,_⟩ := executeLoop11 rest s10 b c.vto_copy_7 c.vcumsum_1
  obtain ⟨s12,t12⟩ := executeDense12 rest b c s11
  obtain ⟨s13,t13⟩ := executeDense13 rest b c s12
  obtain ⟨s14,t14⟩ := executeDense14 rest b c s13
  obtain ⟨s15,t15⟩ := executeDense15 rest b c s14
  obtain ⟨s16,t16⟩ := executeDense16 rest b c s15
  obtain ⟨s17,t17⟩ := executeDense17 rest b c s16
  obtain ⟨s18,t18⟩ := executeDense18 rest b c s17
  obtain ⟨s19,t19⟩ := executeDense19 rest b c s18
  rw [candidate_source]
  refine ⟨s19, ?_⟩
  simpa only [List.append_assoc] using t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10.concat (t11.concat (t12.concat (t13.concat (t14.concat (t15.concat (t16.concat (t17.concat (t18.concat (t19)))))))))))))))))))

#axiomsClean execute_candidate
end
end VeriTile.Triton.FP.FusedDProbsPair

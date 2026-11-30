import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.FirstRowIndex
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.FirstRowScatter
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.PermuteInput
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Witness

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_padded.AdmittedInput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PaddedRoutes (parameterWord)
open VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16 negativeInput)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model)
open FPWitness (bounds)
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 31000

attribute [local irreducible] ComputeKernel.surfaceBody runOriginal3 in
theorem original_prefix_on_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b original_prefix_code state t ∧ OriginalCopies t ∧ OriginalFirstRoute t := by
  obtain ⟨s0,t0,f0⟩ := executeRank0 rest state b c.parameter0 c.vtopk_value
  have scores : FirstRow.Scores s0 := by
    intro i
    rw [f0 "parameter0" i (Or.inl (by decide))]
    change parameterWord 0 150 i.val = _
    simp [parameterWord,VeriTile.Triton.FP.PermuteProbabilityPair.zero32,show i.val / 128 < 150 by omega]
  obtain ⟨s1,t1,indices,f1⟩ := FirstRow.original_top rest s0 b scores c.parameter0 c.vtopk_index
  obtain ⟨s2,t2,selections,f2⟩ := FirstRow.original_scatter rest s1 b indices c.vtopk_index c.vscatter
  have input : SourceZero s2 := by
    intro j
    rw [f2 "input0" j (by decide), f1 "input0" j (by decide), f0 "input0" j (Or.inl (by decide))]
    rfl
  obtain ⟨s3,traced,copied,f3⟩ := trace_original_copy rest b 524288 s2 input c.input0 c.vto_copy_5
  have t3 : Trace (model rest) b stageOriginal3.surfaceBody s2 s3 := by
    rw [←widthOriginal3_exact]
    exact traced
  refine ⟨s3,?_,copied,?_⟩
  · unfold original_prefix_code
    exact ((t0.concat t1).concat t2).concat t3
  · change (s3.mem "vscatter" 0).read .bool=Bool.true
    rw [f3 "vscatter" 0 (by decide),selections]
    rfl

attribute [local irreducible] ComputeKernel.surfaceBody runCandidate3 in
theorem candidate_prefix_on_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b candidate_prefix_code state t ∧ NegativeCopies t := by
  obtain ⟨s0,t0,f0⟩ := VeriTile.Triton.FP.FusedPermutePair.executeRank0 rest state b c.parameter0 c.candidate_vtopk_value
  obtain ⟨s1,t1,f1⟩ := VeriTile.Triton.FP.FusedPermutePair.executeRank1 rest s0 b c.parameter0 c.candidate_vtopk_index
  obtain ⟨s2,t2,f2⟩ := VeriTile.Triton.FP.FusedPermutePair.executeLoop2 rest s1 b c.candidate_vtopk_index c.candidate_vscatter
  have input : SourceZero s2 := by
    intro j
    rw [f2 "input0" j (Or.inl (by decide)), f1 "input0" j (Or.inl (by decide)), f0 "input0" j (Or.inl (by decide))]
    rfl
  obtain ⟨s3,traced,copied⟩ := trace_candidate_copy rest b 524288 s2 input c.input0 c.candidate_vto_copy_5
  have t3 : Trace (model rest) b stageCandidate3.surfaceBody s2 s3 := by
    rw [←widthCandidate3_exact]
    exact traced
  refine ⟨s3,?_,copied⟩
  unfold candidate_prefix_code
  exact ((t0.concat t1).concat t2).concat t3

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem original_on_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute_padded.Kernels.original.surfaceBody state t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  obtain ⟨s3,t0,h0,r0⟩ := original_prefix_on_input rest b c
  obtain ⟨s9,t1,h1,r1⟩ := original_block4 rest b c s3 h0 r0
  obtain ⟨s11,t2,h2,r2,head⟩ := original_block10 rest b c s9 h1 r1
  obtain ⟨s17,t3,h3,matched⟩ := original_block12 rest b c s11 h2 r2 head
  obtain ⟨out,t4,value⟩ := original_suffix rest b c s17 h3 matched
  refine ⟨out,?_,value⟩
  rw [original_source]
  simpa only [original_prefix_code,original_block4_code,original_block10_code,
    original_block12_code,original_suffix_code,List.append_assoc] using
    t0.concat (t1.concat (t2.concat (t3.concat t4)))

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem candidate_on_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute_padded.Kernels.candidate.surfaceBody state t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨s3,t0,h0⟩ := candidate_prefix_on_input rest b c
  obtain ⟨s9,t1,h1⟩ := candidate_block4 rest b c s3 h0
  obtain ⟨s15,t2,h2⟩ := candidate_block10 rest b c s9 h1
  obtain ⟨s19,t3,h3⟩ := candidate_block16 rest b c s15 h2
  obtain ⟨out,t4,value⟩ := candidate_suffix rest b c s19 h3
  refine ⟨out,?_,value⟩
  rw [candidate_source]
  simpa only [candidate_prefix_code,candidate_block4_code,candidate_block10_code,
    candidate_block16_code,candidate_suffix_code,List.append_assoc] using
    t0.concat (t1.concat (t2.concat (t3.concat t4)))

private theorem attach (kernel : ComputeKernel) (M : Algebra Word) (t : State Word)
    (initializes : (⟨kernel,M,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ : Invocation Word).initial state=state)
    (trace : Trace M bounds kernel.surfaceBody state t) :
    ScheduleSafe bounds [{kernel:=kernel,backend:=M,pids:=fun _=>0}] state ∧
    runSchedule [{kernel:=kernel,backend:=M,pids:=fun _=>0}] state=some t := by
  exact ⟨by simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,initializes] using trace.safe,
    by simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,initializes] using trace.ran⟩

theorem runs (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] state ∧
      ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] state ∧
      runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] state=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] state=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (store16 minus16) ∧
      right.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  have capacities : Caps bounds := by
    constructor <;> decide +kernel
  obtain ⟨left,done,outLeft⟩ := original_on_input rest bounds capacities
  obtain ⟨right,finished,outRight⟩ := candidate_on_input rest bounds capacities
  have l := attach Kernels.original (model rest) left (by rfl) done
  have r := attach Kernels.candidate (model rest) right (by rfl) finished
  exact ⟨left,right,l.1,r.1,l.2,r.2,outLeft,outRight⟩

#axiomsClean runs
end
end VeriTile.Bench.PretrainKernels.local_fused_permute_padded.AdmittedInput

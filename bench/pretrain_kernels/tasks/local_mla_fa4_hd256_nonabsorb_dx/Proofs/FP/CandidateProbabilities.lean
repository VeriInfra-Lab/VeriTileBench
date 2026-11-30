import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.SecondKeyReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.ProjectionReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateFrontSource.SecondPass
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateSecondPass
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateProbabilities
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest headLane32 one16 sixteen32 inverse16 sixteen16 queryWord keyWord)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep Probability Mask)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateProbabilityWords (narrowed)
open CandidateFrontSource (donorBody targetBody former limits names)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000
set_option linter.unusedVariables false

structure Ready (s : State Word) : Prop where
  earlier : Probability s "candidate_vsoftmax"
  later : Probability s "candidate_vsoftmax_1"
  earlierWeights : MemoryAs s "candidate_vto_copy_22" 131072 narrowed
  laterWeights : MemoryAs s "candidate_vto_copy_25" 131072 narrowed
  earlierMask : Mask s "candidate_vgt"
  laterMask : Mask s "candidate_vgt_1"
  values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16)
  firstQuery : MemoryAs s "candidate_vto_copy_20" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  secondQuery : MemoryAs s "candidate_vto_copy_23" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  normalizedKey : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16)
  outputWeights : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  firstKey : MemoryAs s "candidate_vto_copy_21" 262144
    (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))
  secondKey : MemoryAs s "candidate_vto_copy_24" 262144
    (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))
  queryRaw : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyRaw : MemoryAs s "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32)
  keyInverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
  queryProjection : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyProjection : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16))

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (CandidateForward.backend rest) limits (targetBody.take 378) (job.initial WitnessInput.sample) t ∧ Ready t := by
  let s := job.initial WitnessInput.sample
  let b := former
  have fit : Fits b := witness_fits
  obtain ⟨s0,t0,input_candidate_vadd,input_candidate_vadd_1,input_candidate_vmul_2,input_candidate_vmul_3,input_candidate_vmul_5,input_candidate_vmul_6,input_candidate_vto_copy,input_input0⟩ := candidate_chunk0 rest b fit s
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
    (by intro i _; rw [Invocation.initial_mem]; rfl)
  have castFits (r : RegionName) (n : Nat) (present : (r,n) ∈ candidateCastPorts) : n ≤ b r :=
    fit r n (of_decide_eq_true (List.all_eq_true.mp candidate_cast_ports_declared (r,n) present))
  obtain ⟨s1,t1,input_candidate_vto_copy,input_candidate_vto_copy_1,input_candidate_vto_copy_2,input_candidate_vto_copy_3,input_candidate_vto_copy_4,input_candidate_vto_copy_5,input_candidate_vto_copy_6,input_input0⟩ := candidate_chunk1 rest b castFits s0 input_candidate_vadd input_candidate_vadd_1 input_candidate_vmul_2 input_candidate_vmul_3 input_candidate_vmul_5 input_candidate_vmul_6 input_candidate_vto_copy input_input0
  have beforeQuery := input_input0
  have casts := input_candidate_vto_copy
  obtain ⟨s2,t2,input_candidate_vmm_1,input_candidate_vto_copy_3,input_candidate_vto_copy_4,input_candidate_vto_copy_5,input_candidate_vto_copy_6,input_input0⟩ := candidate_chunk2 rest b fit s1 input_candidate_vto_copy input_candidate_vto_copy_1 input_candidate_vto_copy_2 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨queryRaw, queryInverse⟩ := ProjectionReadback.query_saved rest b fit s1 s2 beforeQuery casts
    (by simpa only [List.append_assoc] using t2)
  have gainAt2 := input_candidate_vto_copy_4
  have beforeKey := input_input0
  have keyWeight := input_candidate_vto_copy_3
  obtain ⟨s3,t3,input_candidate_vmm_1,input_candidate_vmm_2,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk3 rest b fit s2 input_candidate_vmm_1 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨keyRaw, keyInverse⟩ := ProjectionReadback.key_saved rest b fit s2 s3 beforeKey keyWeight
    (by simpa only [List.append_assoc] using t3)
  have headsAt3 := input_candidate_vto_copy_5
  obtain ⟨s4,t4,input_candidate_vcat,input_candidate_vcat_1,input_candidate_vmm_1,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk4 rest b fit s3 input_candidate_vmm_1 input_candidate_vmm_2 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s5,t5,input_candidate_vbmm_1,input_candidate_vcat_2,input_candidate_vcat_3,input_candidate_vto_copy_20,input_candidate_vto_copy_21,input_candidate_vto_copy_6⟩ := candidate_chunk5 rest b fit s4 input_candidate_vcat input_candidate_vcat_1 input_candidate_vmm_1 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s6, t6, earlier, earlierWeights, earlierMask⟩ := local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass.execute rest s5
    input_candidate_vbmm_1 input_candidate_vcat_2 input_candidate_vcat_3 input_candidate_vto_copy_20
    input_candidate_vto_copy_21 input_candidate_vto_copy_6
  have initialRun : Trace (CandidateForward.backend rest) b (donorBody.take 326) s s6 :=
    pin (t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat t6)))))) (by
      simp only [List.append_assoc]
      rfl)
  have first := CandidateForward.transport initialRun
  obtain ⟨u, replay, later, laterWeights, laterMask, secondQuery⟩ :=
    local_mla_fa4_hd256_nonabsorb_wgrad.CandidateSecondPass.execute rest (relabel names.symm s6)
      (source_memory (names := names) (source := "candidate_vcat_2") (by decide +kernel)
        (keep t6 (by decide +kernel) input_candidate_vcat_2))
      (source_memory (names := names) (source := "candidate_vcat_3") (by decide +kernel)
        (keep t6 (by decide +kernel) input_candidate_vcat_3))
  have secondKey := SecondKeyReadback.readback rest _ u
    (source_memory (names := names) (source := "candidate_vcat_3") (by decide +kernel)
      (keep t6 (by decide +kernel) input_candidate_vcat_3)) replay
  have second := CandidateFrontSource.SecondPass.transport (CandidateForward.backend rest) s6 u replay
  have ran : Trace (CandidateForward.backend rest) limits (targetBody.take 378) s (relabel names u) :=
    pin (first.concat second) (List.take_add (i := 326) (j := 52)).symm
  have from3 := t4.concat (t5.concat t6)
  have from2 := t3.concat from3
  have from1 := t2.concat from2
  refine ⟨_, ran, ⟨keep second (by decide +kernel) earlier,
    target_memory (names := names) (source := "candidate_vsoftmax_1") (by decide +kernel) later,
    keep second (by decide +kernel) earlierWeights,
    target_memory (names := names) (source := "candidate_vto_copy_25") (by decide +kernel) laterWeights,
    keep second (by decide +kernel) earlierMask,
    target_memory (names := names) (source := "candidate_vgt_1") (by decide +kernel) laterMask,
    keep second (by decide +kernel) (keep t6 (by decide +kernel) input_candidate_vbmm_1),
    keep second (by decide +kernel) (keep t6 (by decide +kernel) input_candidate_vto_copy_20),
    target_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) secondQuery,
    keep second (by decide +kernel) (keep (t5.concat t6) (by decide +kernel) input_candidate_vto_copy_19),
    keep second (by decide +kernel) (keep t6 (by decide +kernel) input_candidate_vto_copy_6),
    keep second (by decide +kernel) (keep t6 (by decide +kernel) input_candidate_vto_copy_21),
    target_memory (names := names) (source := "candidate_vto_copy_24") (by decide +kernel) secondKey,
    keep second (by decide +kernel) (keep from2 (by decide +kernel) queryRaw),
    keep second (by decide +kernel) (keep from2 (by decide +kernel) queryInverse),
    keep second (by decide +kernel) (keep from3 (by decide +kernel) keyRaw),
    keep second (by decide +kernel) (keep from3 (by decide +kernel) keyInverse),
    keep second (by decide +kernel) (keep from1 (by decide +kernel) casts),
    keep second (by decide +kernel) (keep from1 (by decide +kernel) input_candidate_vto_copy_1),
    keep second (by decide +kernel) (keep from1 (by decide +kernel) input_candidate_vto_copy_2),
    keep second (by decide +kernel) (keep from2 (by decide +kernel) keyWeight),
    keep second (by decide +kernel) (keep from2 (by decide +kernel) gainAt2),
    keep second (by decide +kernel) (keep from3 (by decide +kernel) headsAt3)⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateProbabilities

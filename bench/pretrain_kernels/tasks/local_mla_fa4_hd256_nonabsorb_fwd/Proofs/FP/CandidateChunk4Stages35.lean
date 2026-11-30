import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateRotaryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate37Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate40Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate41Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate42Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate43Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate44Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate45Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate46Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate47Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate48Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code renamed : List ComputeStmt} {s t : State Word}
    (same : code = renamed) (verified : Trace M b code s t) :
    Trace M b renamed s t := same ▸ verified

attribute [local irreducible] runCandidate35 runCandidate36 runCandidate37

theorem candidate_chunk4_stages_35_37 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vmm_2 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate35.surfaceBody ++ (candidate36.surfaceBody ++ (candidate37.surfaceBody))) s t ∧
      MemoryAs t "candidate_vsub" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack35 := runCandidate35 stageModel 65536 s
  let s35 := pack35.val
  have trace35 : Trace (model primitive) b candidate35.surfaceBody s s35 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthCandidate35_exact)
      ⟨pack35.property, safeCandidate35 stageModel 65536 s b (fit "candidate_vmm_1" 524288 (by decide)) (by decide) (fit "candidate_vmul_11" 65536 (by decide))⟩
  have frame35 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_11" ∨ 65536≤off → s35.mem x off=s.mem x off :=
    frameCandidate35 stageModel 65536 s
  have words35 : MemoryAs s35 "candidate_vmul_11" 65536 (fun _ => bf plus16) := stageWordsCandidate35 stageModel 65536 s (by decide) mem_candidate_vmm_1
  have keep_candidate_vmm_1_35 : MemoryAs s35 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame35 (by decide) mem_candidate_vmm_1
  have keep_candidate_vmm_2_35 : MemoryAs s35 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame35 (by decide) mem_candidate_vmm_2
  have keep_candidate_vto_copy_19_35 : MemoryAs s35 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame35 (by decide) mem_candidate_vto_copy_19
  have keep_candidate_vto_copy_5_35 : MemoryAs s35 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame35 (by decide) mem_candidate_vto_copy_5
  have keep_candidate_vto_copy_6_35 : MemoryAs s35 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame35 (by decide) mem_candidate_vto_copy_6
  let pack36 := runCandidate36 stageModel 65536 s35
  let s36 := pack36.val
  have trace36 : Trace (model primitive) b candidate36.surfaceBody s35 s36 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthCandidate36_exact)
      ⟨pack36.property, safeCandidate36 stageModel 65536 s35 b (fit "candidate_vmm_1" 524288 (by decide)) (by decide) (fit "candidate_vmul_12" 65536 (by decide))⟩
  have frame36 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_12" ∨ 65536≤off → s36.mem x off=s35.mem x off :=
    frameCandidate36 stageModel 65536 s35
  have words36 : MemoryAs s36 "candidate_vmul_12" 65536 (fun _ => bf plus16) := stageWordsCandidate36 stageModel 65536 s35 (by decide) keep_candidate_vmm_1_35
  have keep_candidate_vmm_1_36 : MemoryAs s36 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame36 (by decide) keep_candidate_vmm_1_35
  have keep_candidate_vmm_2_36 : MemoryAs s36 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame36 (by decide) keep_candidate_vmm_2_35
  have keep_candidate_vto_copy_19_36 : MemoryAs s36 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame36 (by decide) keep_candidate_vto_copy_19_35
  have keep_candidate_vto_copy_5_36 : MemoryAs s36 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame36 (by decide) keep_candidate_vto_copy_5_35
  have keep_candidate_vto_copy_6_36 : MemoryAs s36 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame36 (by decide) keep_candidate_vto_copy_6_35
  have keep_candidate_vmul_11_36 : MemoryAs s36 "candidate_vmul_11" 65536 (fun _ => bf plus16) :=
    memory_preserve frame36 (by decide) words35
  let pack37 := runCandidate37 primitive 65536 s36
  let s37 := pack37.val
  have trace37 : Trace (model primitive) b candidate37.surfaceBody s36 s37 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate37_exact).trans candidate37_shared.symm)
      ⟨pack37.property, safeCandidate37 primitive 65536 s36 b (fit "candidate_vmul_11" 65536 (by decide)) (fit "candidate_vmul_12" 65536 (by decide)) (by decide) (fit "candidate_vsub" 65536 (by decide))⟩
  have frame37 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vsub" ∨ 65536≤off → s37.mem x off=s36.mem x off :=
    frameCandidate37 primitive 65536 s36
  have words37 : MemoryAs s37 "candidate_vsub" 65536 (fun _ => bf plus16) := stageWordsCandidate37 primitive 65536 s36 (by decide) keep_candidate_vmul_11_36 words36
  have keep_candidate_vmm_1_37 : MemoryAs s37 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame37 (by decide) keep_candidate_vmm_1_36
  have keep_candidate_vmm_2_37 : MemoryAs s37 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame37 (by decide) keep_candidate_vmm_2_36
  have keep_candidate_vto_copy_19_37 : MemoryAs s37 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame37 (by decide) keep_candidate_vto_copy_19_36
  have keep_candidate_vto_copy_5_37 : MemoryAs s37 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame37 (by decide) keep_candidate_vto_copy_5_36
  have keep_candidate_vto_copy_6_37 : MemoryAs s37 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame37 (by decide) keep_candidate_vto_copy_6_36
  exact ⟨s37,trace35.concat (trace36.concat (trace37)),words37,keep_candidate_vmm_1_37,keep_candidate_vmm_2_37,keep_candidate_vto_copy_19_37,keep_candidate_vto_copy_5_37,keep_candidate_vto_copy_6_37⟩

#axiomsClean candidate_chunk4_stages_35_37

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk4Stage41Trace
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

attribute [local irreducible] runCandidate38 runCandidate39 runCandidate40

theorem candidate_chunk4_stages_38_41 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words37 : MemoryAs s "candidate_vsub" 65536 (fun _ => bf plus16))
    (keep_candidate_vmm_1_37 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vmm_2_37 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_37 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_37 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_37 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate38.surfaceBody ++ (candidate39.surfaceBody ++ (candidate40.surfaceBody ++ (candidate41.surfaceBody)))) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack38 := runCandidate38 stageModel 65536 s
  let s38 := pack38.val
  have trace38 : Trace (model primitive) b candidate38.surfaceBody s s38 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthCandidate38_exact)
      ⟨pack38.property, safeCandidate38 stageModel 65536 s b (fit "candidate_vmm_1" 524288 (by decide)) (by decide) (fit "candidate_vmul_13" 65536 (by decide))⟩
  have frame38 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_13" ∨ 65536≤off → s38.mem x off=s.mem x off :=
    frameCandidate38 stageModel 65536 s
  have words38 : MemoryAs s38 "candidate_vmul_13" 65536 (fun _ => bf plus16) := stageWordsCandidate38 stageModel 65536 s (by decide) keep_candidate_vmm_1_37
  have keep_candidate_vmm_1_38 : MemoryAs s38 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame38 (by decide) keep_candidate_vmm_1_37
  have keep_candidate_vmm_2_38 : MemoryAs s38 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame38 (by decide) keep_candidate_vmm_2_37
  have keep_candidate_vto_copy_19_38 : MemoryAs s38 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame38 (by decide) keep_candidate_vto_copy_19_37
  have keep_candidate_vto_copy_5_38 : MemoryAs s38 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame38 (by decide) keep_candidate_vto_copy_5_37
  have keep_candidate_vto_copy_6_38 : MemoryAs s38 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame38 (by decide) keep_candidate_vto_copy_6_37
  have keep_candidate_vsub_38 : MemoryAs s38 "candidate_vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame38 (by decide) words37
  let pack39 := runCandidate39 stageModel 65536 s38
  let s39 := pack39.val
  have trace39 : Trace (model primitive) b candidate39.surfaceBody s38 s39 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthCandidate39_exact)
      ⟨pack39.property, safeCandidate39 stageModel 65536 s38 b (fit "candidate_vmm_1" 524288 (by decide)) (by decide) (fit "candidate_vmul_14" 65536 (by decide))⟩
  have frame39 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_14" ∨ 65536≤off → s39.mem x off=s38.mem x off :=
    frameCandidate39 stageModel 65536 s38
  have words39 : MemoryAs s39 "candidate_vmul_14" 65536 (fun _ => bf plus16) := stageWordsCandidate39 stageModel 65536 s38 (by decide) keep_candidate_vmm_1_38
  have keep_candidate_vmm_1_39 : MemoryAs s39 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame39 (by decide) keep_candidate_vmm_1_38
  have keep_candidate_vmm_2_39 : MemoryAs s39 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame39 (by decide) keep_candidate_vmm_2_38
  have keep_candidate_vto_copy_19_39 : MemoryAs s39 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame39 (by decide) keep_candidate_vto_copy_19_38
  have keep_candidate_vto_copy_5_39 : MemoryAs s39 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame39 (by decide) keep_candidate_vto_copy_5_38
  have keep_candidate_vto_copy_6_39 : MemoryAs s39 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame39 (by decide) keep_candidate_vto_copy_6_38
  have keep_candidate_vsub_39 : MemoryAs s39 "candidate_vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame39 (by decide) keep_candidate_vsub_38
  have keep_candidate_vmul_13_39 : MemoryAs s39 "candidate_vmul_13" 65536 (fun _ => bf plus16) :=
    memory_preserve frame39 (by decide) words38
  let pack40 := runCandidate40 primitive 65536 s39
  let s40 := pack40.val
  have trace40 : Trace (model primitive) b candidate40.surfaceBody s39 s40 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate40_exact).trans candidate40_shared.symm)
      ⟨pack40.property, safeCandidate40 primitive 65536 s39 b (fit "candidate_vmul_13" 65536 (by decide)) (fit "candidate_vmul_14" 65536 (by decide)) (by decide) (fit "candidate_vadd_4" 65536 (by decide))⟩
  have frame40 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_4" ∨ 65536≤off → s40.mem x off=s39.mem x off :=
    frameCandidate40 primitive 65536 s39
  have words40 : MemoryAs s40 "candidate_vadd_4" 65536 (fun _ => bf plus16) := stageWordsCandidate40 primitive 65536 s39 (by decide) keep_candidate_vmul_13_39 words39
  have keep_candidate_vmm_1_40 : MemoryAs s40 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame40 (by decide) keep_candidate_vmm_1_39
  have keep_candidate_vmm_2_40 : MemoryAs s40 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame40 (by decide) keep_candidate_vmm_2_39
  have keep_candidate_vto_copy_19_40 : MemoryAs s40 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame40 (by decide) keep_candidate_vto_copy_19_39
  have keep_candidate_vto_copy_5_40 : MemoryAs s40 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame40 (by decide) keep_candidate_vto_copy_5_39
  have keep_candidate_vto_copy_6_40 : MemoryAs s40 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame40 (by decide) keep_candidate_vto_copy_6_39
  have keep_candidate_vsub_40 : MemoryAs s40 "candidate_vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame40 (by decide) keep_candidate_vsub_39
  obtain ⟨s41,trace41,words41,keep_candidate_vmm_1_41,keep_candidate_vmm_2_41,
      keep_candidate_vto_copy_19_41,keep_candidate_vto_copy_5_41,keep_candidate_vto_copy_6_41⟩ :=
    candidate_chunk4_stages_38_41_step_41 rest b fit s40 words40 keep_candidate_vsub_40
      keep_candidate_vmm_1_40 keep_candidate_vmm_2_40 keep_candidate_vto_copy_19_40
      keep_candidate_vto_copy_5_40 keep_candidate_vto_copy_6_40
  exact ⟨s41,trace38.concat (trace39.concat (trace40.concat (trace41))),words41,keep_candidate_vmm_1_41,keep_candidate_vmm_2_41,keep_candidate_vto_copy_19_41,keep_candidate_vto_copy_5_41,keep_candidate_vto_copy_6_41⟩

#axiomsClean candidate_chunk4_stages_38_41

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

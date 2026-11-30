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

attribute [local irreducible] runCandidate45 runCandidate46 runCandidate47 runCandidate48

theorem candidate_chunk4_stages_45_48 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words44 : MemoryAs s "candidate_vsub_1" 8192 (fun _ => bf plus16))
    (keep_candidate_vmm_1_44 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vmm_2_44 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_44 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_44 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_44 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vcat_44 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate45.surfaceBody ++ (candidate46.surfaceBody ++ (candidate47.surfaceBody ++ (candidate48.surfaceBody)))) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack45 := runCandidate45 primitive 8192 s
  let s45 := pack45.val
  have trace45 : Trace (model primitive) b candidate45.surfaceBody s s45 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate45_exact).trans candidate45_shared.symm)
      ⟨pack45.property, safeCandidate45 primitive 8192 s b (fit "candidate_vmm_2" 81920 (by decide)) (by decide) (fit "candidate_vmul_17" 8192 (by decide))⟩
  have frame45 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_17" ∨ 8192≤off → s45.mem x off=s.mem x off :=
    frameCandidate45 primitive 8192 s
  have words45 : MemoryAs s45 "candidate_vmul_17" 8192 (fun _ => bf plus16) := stageWordsCandidate45 primitive 8192 s (by decide) keep_candidate_vmm_2_44
  have keep_candidate_vmm_1_45 : MemoryAs s45 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame45 (by decide) keep_candidate_vmm_1_44
  have keep_candidate_vmm_2_45 : MemoryAs s45 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame45 (by decide) keep_candidate_vmm_2_44
  have keep_candidate_vto_copy_19_45 : MemoryAs s45 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame45 (by decide) keep_candidate_vto_copy_19_44
  have keep_candidate_vto_copy_5_45 : MemoryAs s45 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame45 (by decide) keep_candidate_vto_copy_5_44
  have keep_candidate_vto_copy_6_45 : MemoryAs s45 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame45 (by decide) keep_candidate_vto_copy_6_44
  have keep_candidate_vcat_45 : MemoryAs s45 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame45 (by decide) keep_candidate_vcat_44
  have keep_candidate_vsub_1_45 : MemoryAs s45 "candidate_vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame45 (by decide) words44
  let pack46 := runCandidate46 primitive 8192 s45
  let s46 := pack46.val
  have trace46 : Trace (model primitive) b candidate46.surfaceBody s45 s46 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate46_exact).trans candidate46_shared.symm)
      ⟨pack46.property, safeCandidate46 primitive 8192 s45 b (fit "candidate_vmm_2" 81920 (by decide)) (by decide) (fit "candidate_vmul_18" 8192 (by decide))⟩
  have frame46 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_18" ∨ 8192≤off → s46.mem x off=s45.mem x off :=
    frameCandidate46 primitive 8192 s45
  have words46 : MemoryAs s46 "candidate_vmul_18" 8192 (fun _ => bf plus16) := stageWordsCandidate46 primitive 8192 s45 (by decide) keep_candidate_vmm_2_45
  have keep_candidate_vmm_1_46 : MemoryAs s46 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame46 (by decide) keep_candidate_vmm_1_45
  have keep_candidate_vto_copy_19_46 : MemoryAs s46 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame46 (by decide) keep_candidate_vto_copy_19_45
  have keep_candidate_vto_copy_5_46 : MemoryAs s46 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame46 (by decide) keep_candidate_vto_copy_5_45
  have keep_candidate_vto_copy_6_46 : MemoryAs s46 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame46 (by decide) keep_candidate_vto_copy_6_45
  have keep_candidate_vcat_46 : MemoryAs s46 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) keep_candidate_vcat_45
  have keep_candidate_vsub_1_46 : MemoryAs s46 "candidate_vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) keep_candidate_vsub_1_45
  have keep_candidate_vmul_17_46 : MemoryAs s46 "candidate_vmul_17" 8192 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) words45
  let pack47 := runCandidate47 primitive 8192 s46
  let s47 := pack47.val
  have trace47 : Trace (model primitive) b candidate47.surfaceBody s46 s47 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate47_exact).trans candidate47_shared.symm)
      ⟨pack47.property, safeCandidate47 primitive 8192 s46 b (fit "candidate_vmul_17" 8192 (by decide)) (fit "candidate_vmul_18" 8192 (by decide)) (by decide) (fit "candidate_vadd_5" 8192 (by decide))⟩
  have frame47 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_5" ∨ 8192≤off → s47.mem x off=s46.mem x off :=
    frameCandidate47 primitive 8192 s46
  have words47 : MemoryAs s47 "candidate_vadd_5" 8192 (fun _ => bf plus16) := stageWordsCandidate47 primitive 8192 s46 (by decide) keep_candidate_vmul_17_46 words46
  have keep_candidate_vmm_1_47 : MemoryAs s47 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame47 (by decide) keep_candidate_vmm_1_46
  have keep_candidate_vto_copy_19_47 : MemoryAs s47 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame47 (by decide) keep_candidate_vto_copy_19_46
  have keep_candidate_vto_copy_5_47 : MemoryAs s47 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame47 (by decide) keep_candidate_vto_copy_5_46
  have keep_candidate_vto_copy_6_47 : MemoryAs s47 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame47 (by decide) keep_candidate_vto_copy_6_46
  have keep_candidate_vcat_47 : MemoryAs s47 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame47 (by decide) keep_candidate_vcat_46
  have keep_candidate_vsub_1_47 : MemoryAs s47 "candidate_vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame47 (by decide) keep_candidate_vsub_1_46
  let pack48 := runCandidate48 primitive 16384 s47
  let s48 := pack48.val
  have trace48 : Trace (model primitive) b candidate48.surfaceBody s47 s48 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate48_exact).trans candidate48_shared.symm)
      ⟨pack48.property, safeCandidate48 primitive 16384 s47 b (fit "candidate_vsub_1" 8192 (by decide)) (fit "candidate_vadd_5" 8192 (by decide)) (by decide) (fit "candidate_vcat_1" 16384 (by decide))⟩
  have frame48 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vcat_1" ∨ 16384≤off → s48.mem x off=s47.mem x off :=
    frameCandidate48 primitive 16384 s47
  have words48 : MemoryAs s48 "candidate_vcat_1" 16384 (fun _ => bf plus16) := stageWordsCandidate48 primitive 16384 s47 (by decide) keep_candidate_vsub_1_47 words47
  have keep_candidate_vmm_1_48 : MemoryAs s48 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame48 (by decide) keep_candidate_vmm_1_47
  have keep_candidate_vto_copy_19_48 : MemoryAs s48 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame48 (by decide) keep_candidate_vto_copy_19_47
  have keep_candidate_vto_copy_5_48 : MemoryAs s48 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame48 (by decide) keep_candidate_vto_copy_5_47
  have keep_candidate_vto_copy_6_48 : MemoryAs s48 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame48 (by decide) keep_candidate_vto_copy_6_47
  have keep_candidate_vcat_48 : MemoryAs s48 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame48 (by decide) keep_candidate_vcat_47
  exact ⟨s48,trace45.concat (trace46.concat (trace47.concat (trace48))),keep_candidate_vcat_48,words48,keep_candidate_vmm_1_48,keep_candidate_vto_copy_19_48,keep_candidate_vto_copy_5_48,keep_candidate_vto_copy_6_48⟩

#axiomsClean candidate_chunk4_stages_45_48

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

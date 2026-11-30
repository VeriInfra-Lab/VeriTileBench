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

attribute [local irreducible] runCandidate42 runCandidate43 runCandidate44

theorem candidate_chunk4_stages_42_44 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words41 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keep_candidate_vmm_1_41 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vmm_2_41 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_41 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_41 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_41 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate42.surfaceBody ++ (candidate43.surfaceBody ++ (candidate44.surfaceBody))) s t ∧
      MemoryAs t "candidate_vsub_1" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack42 := runCandidate42 primitive 8192 s
  let s42 := pack42.val
  have trace42 : Trace (model primitive) b candidate42.surfaceBody s s42 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate42_exact).trans candidate42_shared.symm)
      ⟨pack42.property, safeCandidate42 primitive 8192 s b (fit "candidate_vmm_2" 81920 (by decide)) (by decide) (fit "candidate_vmul_15" 8192 (by decide))⟩
  have frame42 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_15" ∨ 8192≤off → s42.mem x off=s.mem x off :=
    frameCandidate42 primitive 8192 s
  have words42 : MemoryAs s42 "candidate_vmul_15" 8192 (fun _ => bf plus16) := stageWordsCandidate42 primitive 8192 s (by decide) keep_candidate_vmm_2_41
  have keep_candidate_vmm_1_42 : MemoryAs s42 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame42 (by decide) keep_candidate_vmm_1_41
  have keep_candidate_vmm_2_42 : MemoryAs s42 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame42 (by decide) keep_candidate_vmm_2_41
  have keep_candidate_vto_copy_19_42 : MemoryAs s42 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame42 (by decide) keep_candidate_vto_copy_19_41
  have keep_candidate_vto_copy_5_42 : MemoryAs s42 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame42 (by decide) keep_candidate_vto_copy_5_41
  have keep_candidate_vto_copy_6_42 : MemoryAs s42 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame42 (by decide) keep_candidate_vto_copy_6_41
  have keep_candidate_vcat_42 : MemoryAs s42 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame42 (by decide) words41
  let pack43 := runCandidate43 primitive 8192 s42
  let s43 := pack43.val
  have trace43 : Trace (model primitive) b candidate43.surfaceBody s42 s43 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate43_exact).trans candidate43_shared.symm)
      ⟨pack43.property, safeCandidate43 primitive 8192 s42 b (fit "candidate_vmm_2" 81920 (by decide)) (by decide) (fit "candidate_vmul_16" 8192 (by decide))⟩
  have frame43 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_16" ∨ 8192≤off → s43.mem x off=s42.mem x off :=
    frameCandidate43 primitive 8192 s42
  have words43 : MemoryAs s43 "candidate_vmul_16" 8192 (fun _ => bf plus16) := stageWordsCandidate43 primitive 8192 s42 (by decide) keep_candidate_vmm_2_42
  have keep_candidate_vmm_1_43 : MemoryAs s43 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame43 (by decide) keep_candidate_vmm_1_42
  have keep_candidate_vmm_2_43 : MemoryAs s43 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame43 (by decide) keep_candidate_vmm_2_42
  have keep_candidate_vto_copy_19_43 : MemoryAs s43 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame43 (by decide) keep_candidate_vto_copy_19_42
  have keep_candidate_vto_copy_5_43 : MemoryAs s43 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame43 (by decide) keep_candidate_vto_copy_5_42
  have keep_candidate_vto_copy_6_43 : MemoryAs s43 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame43 (by decide) keep_candidate_vto_copy_6_42
  have keep_candidate_vcat_43 : MemoryAs s43 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame43 (by decide) keep_candidate_vcat_42
  have keep_candidate_vmul_15_43 : MemoryAs s43 "candidate_vmul_15" 8192 (fun _ => bf plus16) :=
    memory_preserve frame43 (by decide) words42
  let pack44 := runCandidate44 primitive 8192 s43
  let s44 := pack44.val
  have trace44 : Trace (model primitive) b candidate44.surfaceBody s43 s44 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate44_exact).trans candidate44_shared.symm)
      ⟨pack44.property, safeCandidate44 primitive 8192 s43 b (fit "candidate_vmul_15" 8192 (by decide)) (fit "candidate_vmul_16" 8192 (by decide)) (by decide) (fit "candidate_vsub_1" 8192 (by decide))⟩
  have frame44 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vsub_1" ∨ 8192≤off → s44.mem x off=s43.mem x off :=
    frameCandidate44 primitive 8192 s43
  have words44 : MemoryAs s44 "candidate_vsub_1" 8192 (fun _ => bf plus16) := stageWordsCandidate44 primitive 8192 s43 (by decide) keep_candidate_vmul_15_43 words43
  have keep_candidate_vmm_1_44 : MemoryAs s44 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame44 (by decide) keep_candidate_vmm_1_43
  have keep_candidate_vmm_2_44 : MemoryAs s44 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame44 (by decide) keep_candidate_vmm_2_43
  have keep_candidate_vto_copy_19_44 : MemoryAs s44 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame44 (by decide) keep_candidate_vto_copy_19_43
  have keep_candidate_vto_copy_5_44 : MemoryAs s44 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame44 (by decide) keep_candidate_vto_copy_5_43
  have keep_candidate_vto_copy_6_44 : MemoryAs s44 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame44 (by decide) keep_candidate_vto_copy_6_43
  have keep_candidate_vcat_44 : MemoryAs s44 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame44 (by decide) keep_candidate_vcat_43
  exact ⟨s44,trace42.concat (trace43.concat (trace44)),words44,keep_candidate_vmm_1_44,keep_candidate_vmm_2_44,keep_candidate_vto_copy_19_44,keep_candidate_vto_copy_5_44,keep_candidate_vto_copy_6_44,keep_candidate_vcat_44⟩

#axiomsClean candidate_chunk4_stages_42_44

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

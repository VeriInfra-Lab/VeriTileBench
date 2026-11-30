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

attribute [local irreducible] runCandidate41 in
private theorem concat41_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (rows : Nat) (fits : rows ≤ 131072) (s : State Word)
    (words40 : MemoryAs s "candidate_vadd_4" 65536 (fun _ => bf plus16))
    (keep_candidate_vsub_40 : MemoryAs s "candidate_vsub" 65536 (fun _ => bf plus16))
    (keep_candidate_vmm_1_40 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vmm_2_40 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_40 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_40 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_40 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate41 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vcat" rows (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let primitive := projectionRest (witnessRest rest)
  let pack41 := runCandidate41 primitive rows s
  let s41 := pack41.val
  have trace41 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate41 rows).surfaceBody s s41 :=
    ⟨pack41.property, safeCandidate41 primitive rows s b (fit "candidate_vsub" 65536 (by decide))
      (fit "candidate_vadd_4" 65536 (by decide)) fits (fits.trans (fit "candidate_vcat" 131072 (by decide)))⟩
  have frame41 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vcat" ∨ rows≤off → s41.mem x off=s.mem x off :=
    frameCandidate41 primitive rows s
  have words41 : MemoryAs s41 "candidate_vcat" rows (fun _ => bf plus16) := stageWordsCandidate41 primitive rows s fits keep_candidate_vsub_40 words40
  have keep_candidate_vmm_1_41 : MemoryAs s41 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame41 (by decide) keep_candidate_vmm_1_40
  have keep_candidate_vmm_2_41 : MemoryAs s41 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame41 (by decide) keep_candidate_vmm_2_40
  have keep_candidate_vto_copy_19_41 : MemoryAs s41 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame41 (by decide) keep_candidate_vto_copy_19_40
  have keep_candidate_vto_copy_5_41 : MemoryAs s41 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame41 (by decide) keep_candidate_vto_copy_5_40
  have keep_candidate_vto_copy_6_41 : MemoryAs s41 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame41 (by decide) keep_candidate_vto_copy_6_40
  exact ⟨s41,trace41,words41,keep_candidate_vmm_1_41,keep_candidate_vmm_2_41,
    keep_candidate_vto_copy_19_41,keep_candidate_vto_copy_5_41,keep_candidate_vto_copy_6_41⟩

theorem candidate_chunk4_stages_38_41_step_41 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : Fits b) (s : State Word)
    (words40 : MemoryAs s "candidate_vadd_4" 65536 (fun _ => bf plus16))
    (keep_candidate_vsub_40 : MemoryAs s "candidate_vsub" 65536 (fun _ => bf plus16))
    (keep_candidate_vmm_1_40 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vmm_2_40 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_40 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_40 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_40 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate41.surfaceBody s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,cat,q,kv,qa,k,v⟩ := concat41_at rest b fit 131072 (Nat.le_refl _) s
    words40 keep_candidate_vsub_40 keep_candidate_vmm_1_40 keep_candidate_vmm_2_40
    keep_candidate_vto_copy_19_40 keep_candidate_vto_copy_5_40 keep_candidate_vto_copy_6_40
  refine ⟨t,?_,cat,q,kv,qa,k,v⟩
  exact trace_at_source
    ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate41_exact).trans candidate41_shared.symm) ran

#axiomsClean candidate_chunk4_stages_38_41_step_41

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQuerySeed
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryNorm
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateKeyLatent
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateKeyNorm
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ProjectedRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf model headLane initialLatent tokens sixteen16 one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude
  (region keep write_frame)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds

structure Result (scratch : String) (s : State Word) : Prop where
  query : MemoryAs s (region scratch "vmm_1") 196608 (fun i =>
    bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s (region scratch "vmm_2") 73728 (fun i =>
    bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s (region scratch "vto_copy_23") 65536
    (fun _ => bf VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)
  keyHeads : MemoryAs s (region scratch "vto_copy_5") 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then
      VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288 (fun _ => bf plus16)

structure Operands (scratch : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 65536 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region scratch "vto_copy") 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (region scratch "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region scratch "vto_copy_2") 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s (region scratch "vto_copy_3") 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s (region scratch "vto_copy_5") 1048576 (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288 (fun _ => bf plus16)

private theorem join_slices {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (start span next : Nat)
    (first : Trace M limits ((code.drop start).take span) s t)
    (later : Trace M limits ((code.drop (start + span)).take next) t u) :
    Trace M limits ((code.drop start).take (span + next)) s u := by
  apply TraceSources.pin (first.concat later)
  rw [List.take_add, List.drop_drop]

#axiomsClean join_slices

private theorem key_weights {s : State Word}
    (prepared : Operands "candidate_" s) :
    MemoryAs s "candidate_vto_copy_3" 294912 (fun i =>
      bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
  intro i hi
  have word := prepared.keyWeight i hi
  by_cases active : i / 512 < 512 ∧ i % 512 = 0
  · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using word
  · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using word

attribute [local irreducible] SourceLayout.candidateBody in
theorem candidate (M : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (model M).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (prepared : Operands "candidate_" s) :
    ∃ t, Trace (model M) limits (ProjectionCorrespondence.candidate shifted) s t ∧ Result "candidate_" t := by
  have tokens : MemoryAs s "input0" 65536 (fun i =>
      bf (VeriTile.Triton.FP.NonAbsorbWideScore.tokens i)) :=
    prepared.tokens
  have queryWeights : MemoryAs s "candidate_vto_copy" 131072 (fun i =>
      bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i hi
    have word := prepared.queryWeight i hi
    by_cases selected : i % 512 = 0
    · simpa only [initialLatent, decide_eq_true selected, if_pos selected, if_true] using word
    · simpa only [initialLatent, decide_eq_false selected, if_neg selected, if_false] using word
  obtain ⟨a, runA, frameA, seed⟩ := CandidateQuerySeed.execute M shifted limits s tokens queryWeights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have writesA : Frames [("candidate_vmm",32768)] s a := write_frame frameA
  obtain ⟨b, runB, normQuery, writesB⟩ := CandidateQueryNorm.execute M shifted a seed
    (keep writesA (by decide) prepared.queryGain)
  have prefixB := writesA.append writesB
  obtain ⟨c, runC, frameC, query⟩ := CandidateQueryHeads.execute M shifted limits b normQuery
    (keep prefixB (by decide) prepared.queryHeads) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have writesC : Frames [("candidate_vmm_1",196608)] b c := write_frame frameC
  have prefixC := prefixB.append writesC
  obtain ⟨d, runD, frameD, latent⟩ := CandidateKeyLatent.execute M shifted limits c
    (keep prefixC (by decide) tokens) (keep prefixC (by decide) (key_weights prepared))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have writesD : Frames [("candidate_vmm_2",73728)] c d := write_frame frameD
  have prefixD := prefixC.append writesD
  obtain ⟨t, runE, normalized, writesE⟩ := CandidateKeyNorm.execute M shifted d divisor latent
    (keep prefixD (by decide) prepared.keyGain)
  let exactCode := SourceLayout.candidateBody shifted
  have at129 := join_slices (code := exactCode) 80 8 41 runA runB
  have at137 := join_slices (code := exactCode) 80 49 8 at129 runC
  have at145 := join_slices (code := exactCode) 80 57 8 at137 runD
  have ran := join_slices (code := exactCode) 80 65 41 at145 runE
  exact ⟨t, ran,
    { query := keep (writesD.append writesE) (by decide) query
      latent := keep writesE (by decide) latent
      normalized := normalized
      keyHeads := keep (prefixD.append writesE) (by decide) prepared.keyHeads
      outputWeight := keep (prefixD.append writesE) (by decide) prepared.outputWeight }⟩

#axiomsClean key_weights
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ProjectedRun

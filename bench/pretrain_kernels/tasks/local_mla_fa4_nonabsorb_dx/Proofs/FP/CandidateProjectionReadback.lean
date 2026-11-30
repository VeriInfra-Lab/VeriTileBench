import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateProjectionReadback

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
  (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 17000000

private abbrev sourceBody :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev donorBounds := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
private abbrev names := local_mla_fa4_te_rope_nonabsorb_fwd.CandidateProjectionSource.names

open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (configured machine)
open local_mla_fa4_nonabsorb_fwd
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

theorem query_saved (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk2_ports → n ≤ b r) (s t : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun i => bf (tokens i)))
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)))
    (ran : Trace (model (witnessRest rest)) b
      (candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody ++ candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody) s t) :
    MemoryAs t "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) ∧
    MemoryAs t "candidate_vrsqrt" 256 (fun _ => fp inverse16) := by
  let primitive := witnessRest rest
  obtain ⟨s16, trace16, frame16, words16⟩ := executeWordsCandidate16 primitive b s mem_input0 (by simpa only [initialLatent,decide_eq_true_eq] using mem_candidate_vto_copy) (fit "input0" 131072 (by decide)) (fit "candidate_vto_copy" 131072 (by decide)) (fit "candidate_vmm" 65536 (by decide))
  let pack17 := runCandidate17 primitive 65536 s16
  let s17 := pack17.val
  have trace17 : Trace (model primitive) b candidate17.surfaceBody s16 s17 := by
    rw [←widthCandidate17_exact]
    exact ⟨pack17.property, safeCandidate17 primitive 65536 s16 b (fit "candidate_vmm" 65536 (by decide)) (by decide) (fit "candidate_vto_copy_16" 65536 (by decide))⟩
  have words17 : MemoryAs s17 "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) := stageWordsCandidate17 primitive 65536 s16 (by decide) words16
  let pack18 := runCandidate18 primitive 65536 s17
  let s18 := pack18.val
  have trace18 : Trace (model primitive) b candidate18.surfaceBody s17 s18 := by
    rw [←widthCandidate18_exact]
    exact ⟨pack18.property, safeCandidate18 primitive 65536 s17 b (fit "candidate_vto_copy_16" 65536 (by decide)) (by decide) (fit "candidate_vpow_1" 65536 (by decide))⟩
  have words18 : MemoryAs s18 "candidate_vpow_1" 65536 (fun _ => fp square32) := stageWordsCandidate18 primitive 65536 s17 (by decide) words17
  let pack19 := runCandidate19 primitive 256 s18
  let s19 := pack19.val
  have trace19 : Trace (model primitive) b candidate19.surfaceBody s18 s19 := by
    rw [←widthCandidate19_exact]
    exact ⟨pack19.property, safeCandidate19 primitive 256 s18 b (fit "candidate_vpow_1" 65536 (by decide)) (by decide) (fit "candidate_vmean" 256 (by decide))⟩
  have words19 : MemoryAs s19 "candidate_vmean" 256 (fun _ => fp square32) := stageWordsCandidate19 primitive 256 s18 (by decide) words18
  let pack20 := runCandidate20 primitive 256 s19
  let s20 := pack20.val
  have trace20 : Trace (model primitive) b candidate20.surfaceBody s19 s20 := by
    rw [←widthCandidate20_exact]
    exact ⟨pack20.property, safeCandidate20 primitive 256 s19 b (fit "candidate_vmean" 256 (by decide)) (by decide) (fit "candidate_vadd_2" 256 (by decide))⟩
  have words20 : MemoryAs s20 "candidate_vadd_2" 256 (fun _ => fp square32) := stageWordsCandidate20 primitive 256 s19 (by decide) words19
  let pack21 := runCandidate21 primitive 256 s20
  let s21 := pack21.val
  have trace21 : Trace (model primitive) b candidate21.surfaceBody s20 s21 := by
    rw [←widthCandidate21_exact]
    exact ⟨pack21.property, safeCandidate21 primitive 256 s20 b (fit "candidate_vadd_2" 256 (by decide)) (by decide) (fit "candidate_vrsqrt" 256 (by decide))⟩
  have words21 : MemoryAs s21 "candidate_vrsqrt" 256 (fun _ => fp inverse16) := stageWordsCandidate21 primitive 256 s20 (by decide) words20
  have ranPrefix := trace16.concat (trace17.concat (trace18.concat (trace19.concat (trace20.concat (trace21)))))
  have combined : ((candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody ++ candidate21.surfaceBody) ++
      (candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody)) = (candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody ++ candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody) := by simp only [List.append_assoc]
  obtain ⟨u, actual, tail⟩ := split (pin ran combined.symm)
  have eq : s21 = u := Option.some.inj (ranPrefix.ran.symm.trans
    (by simpa only [List.append_assoc] using actual.ran))
  have raw := keep (trace18.concat (trace19.concat (trace20.concat trace21)))
    (by decide +kernel) words17
  exact ⟨keep tail (by decide +kernel) (eq ▸ raw), keep tail (by decide +kernel) (eq ▸ words21)⟩

theorem key_saved (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk3_ports → n ≤ b r) (s t : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun i => bf (tokens i)))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840
      (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16)))
    (ran : Trace (model (witnessRest rest)) b
      (candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody) s t) :
    MemoryAs t "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) ∧
    MemoryAs t "candidate_vrsqrt_1" 256 (fun _ => fp inverse16) := by
  let primitive := witnessRest rest
  obtain ⟨s26, trace26, frame26, words26⟩ := executeWordsCandidate26 primitive b s mem_input0 (by simpa only [initialLatent,decide_eq_true_eq] using mem_candidate_vto_copy_3) (fit "input0" 131072 (by decide)) (fit "candidate_vto_copy_3" 163840 (by decide)) (fit "candidate_vmm_2" 81920 (by decide))
  let pack27 := runCandidate27 primitive 65536 s26
  let s27 := pack27.val
  have trace27 : Trace (model primitive) b candidate27.surfaceBody s26 s27 := by
    rw [←widthCandidate27_exact]
    exact ⟨pack27.property, safeCandidate27 primitive 65536 s26 b (fit "candidate_vmm_2" 81920 (by decide)) (by decide) (fit "candidate_vto_copy_18" 65536 (by decide))⟩
  have words27 : MemoryAs s27 "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) := stageWordsCandidate27 primitive 65536 s26 (by decide) words26
  let pack28 := runCandidate28 primitive 65536 s27
  let s28 := pack28.val
  have trace28 : Trace (model primitive) b candidate28.surfaceBody s27 s28 := by
    rw [←widthCandidate28_exact]
    exact ⟨pack28.property, safeCandidate28 primitive 65536 s27 b (fit "candidate_vto_copy_18" 65536 (by decide)) (by decide) (fit "candidate_vpow_2" 65536 (by decide))⟩
  have words28 : MemoryAs s28 "candidate_vpow_2" 65536 (fun _ => fp square32) := stageWordsCandidate28 primitive 65536 s27 (by decide) words27
  let pack29 := runCandidate29 primitive 256 s28
  let s29 := pack29.val
  have trace29 : Trace (model primitive) b candidate29.surfaceBody s28 s29 := by
    rw [←widthCandidate29_exact]
    exact ⟨pack29.property, safeCandidate29 primitive 256 s28 b (fit "candidate_vpow_2" 65536 (by decide)) (by decide) (fit "candidate_vmean_1" 256 (by decide))⟩
  have words29 : MemoryAs s29 "candidate_vmean_1" 256 (fun _ => fp square32) := stageWordsCandidate29 primitive 256 s28 (by decide) words28
  let pack30 := runCandidate30 primitive 256 s29
  let s30 := pack30.val
  have trace30 : Trace (model primitive) b candidate30.surfaceBody s29 s30 := by
    rw [←widthCandidate30_exact]
    exact ⟨pack30.property, safeCandidate30 primitive 256 s29 b (fit "candidate_vmean_1" 256 (by decide)) (by decide) (fit "candidate_vadd_3" 256 (by decide))⟩
  have words30 : MemoryAs s30 "candidate_vadd_3" 256 (fun _ => fp square32) := stageWordsCandidate30 primitive 256 s29 (by decide) words29
  let pack31 := runCandidate31 primitive 256 s30
  let s31 := pack31.val
  have trace31 : Trace (model primitive) b candidate31.surfaceBody s30 s31 := by
    rw [←widthCandidate31_exact]
    exact ⟨pack31.property, safeCandidate31 primitive 256 s30 b (fit "candidate_vadd_3" 256 (by decide)) (by decide) (fit "candidate_vrsqrt_1" 256 (by decide))⟩
  have words31 : MemoryAs s31 "candidate_vrsqrt_1" 256 (fun _ => fp inverse16) := stageWordsCandidate31 primitive 256 s30 (by decide) words30
  have ranPrefix := trace26.concat (trace27.concat (trace28.concat (trace29.concat (trace30.concat (trace31)))))
  have combined : ((candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody) ++
      (candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody)) = (candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody) := by simp only [List.append_assoc]
  obtain ⟨u, actual, tail⟩ := split (pin ran combined.symm)
  have eq : s31 = u := Option.some.inj (ranPrefix.ran.symm.trans
    (by simpa only [List.append_assoc] using actual.ran))
  have raw := keep (trace28.concat (trace29.concat (trace30.concat trace31)))
    (by decide +kernel) words27
  exact ⟨keep tail (by decide +kernel) (eq ▸ raw), keep tail (by decide +kernel) (eq ▸ words31)⟩

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateProjectionReadback

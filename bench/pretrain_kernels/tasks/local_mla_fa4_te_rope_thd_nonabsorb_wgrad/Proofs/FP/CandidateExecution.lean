import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateProjected
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateScorePack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateDirectHeadProductSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateTailSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16 keyWord headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation (machine)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 4200000

private abbrev caps := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev chunk (start count : Nat) := (body.drop start).take count
private abbrev n := CandidateTailSource.names

private abbrev keyCell (i : Nat) :=
  local_mla_fa4_absorb_varlen_dx.CandidateKeyValue.Key.outputWord (i % 1024)

private theorem products_layout :
    CandidateDirectHeadProductSource.slice CandidateDirectHeadProductSource.donor 311 4 ++
      CandidateDirectHeadProductSource.slice CandidateDirectHeadProductSource.donor 315 4 =
    CandidateDirectHeadProductSource.slice CandidateDirectHeadProductSource.donor 311 8 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem products (rest : Algebra Word) (s : State Word) (data : CandidateProjected.Result s) :
    ∃ t, Trace (backend rest) caps (chunk 311 8) s t ∧
      MemoryAs t "candidate_vbmm_2" 131072 keyCell ∧ MemoryAs t "candidate_vbmm_3" 131072 (fun _ => bf plus16) := by
  let M := backend rest
  let A := primitive rest
  let p := CandidateDirectHeadProductSource.names
  have sourceNorm : p.regions "candidate_vto_copy_23" = "candidate_vto_copy_24" := by decide +kernel
  have sourceHeads : p.regions "candidate_vto_copy_5" = "candidate_vto_copy_20" := by decide +kernel
  have coeff := source_memory (names := p) sourceNorm data.norm
  have weights := source_memory (names := p) sourceHeads data.heads
  obtain ⟨a, keys, k⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts.Keys.execute
    A Bool.false (relabel p.symm s) coeff weights
  obtain ⟨t, values, v⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts.Values.execute A Bool.false a
    (keep keys (by decide +kernel) coeff) (keep keys (by decide +kernel) weights)
  have kOut : p.regions "candidate_vbmm_2" = "candidate_vbmm_2" := by decide +kernel
  have vOut : p.regions "candidate_vbmm_3" = "candidate_vbmm_3" := by decide +kernel
  exact ⟨relabel p t, CandidateDirectHeadProductSource.execute M s t (pin (keys.concat values) products_layout),
    target_memory (names := p) kOut (keep values (by decide +kernel) k), target_memory (names := p) vOut v⟩

private theorem front_layout : chunk 311 8 ++ (chunk 319 5 ++ chunk 324 5) = chunk 311 18 := rfl
private theorem tail_layout : chunk 311 18 ++ chunk 329 367 = body.drop 311 := rfl
private theorem donor_layout : CandidateTailSource.slice CandidateTailSource.donor 338 367 =
    CandidateTailSource.donor.drop 338 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem after_rotary (rest : Algebra Word) (s : State Word) (data : CandidateProjected.Result s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (qZero : ZeroMemory s "candidate_vadd_5" 65536) (kZero : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (machine rest) caps (body.drop 311) s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := withBf16Add rest
  obtain ⟨a, heads, key, values⟩ := products cfg s data
  obtain ⟨b, qPack, query⟩ := CandidateScorePack.Query.execute cfg a
    (keep heads (by decide +kernel) data.query) (zero_keep heads (by decide +kernel) qZero)
  obtain ⟨c, kPack, keys⟩ := CandidateScorePack.Key.execute cfg b
    (keep qPack (by decide +kernel) key) (zero_keep (heads.concat qPack) (by decide +kernel) kZero)
  have joinHeads := qPack.concat kPack
  have ran := pin (heads.concat joinHeads) front_layout
  have qPort : n.symm.regions "candidate_vcat_7" = "candidate_vcat_6" := by decide +kernel
  have kPort : n.symm.regions "candidate_vcat_8" = "candidate_vcat_7" := by decide +kernel
  have vPort : n.regions "candidate_vbmm_1" = "candidate_vbmm_3" := by decide +kernel
  have wPort : n.regions "candidate_vto_copy_6" = "candidate_vto_copy_6" := by decide +kernel
  have nPort : n.regions "candidate_vto_copy_22" = "candidate_vto_copy_24" := by decide +kernel
  have gPort : n.regions "input1" = "input1" := by decide +kernel
  have packed : local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.Packed (relabel n.symm c) :=
    ⟨local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score qPort (local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.keep_score kPack (by decide +kernel) query),
      local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score kPort keys,
      source_memory (names := n) vPort (keep joinHeads (by decide +kernel) values),
      source_memory (names := n) wPort (keep ran (by decide +kernel) data.output),
      source_memory (names := n) nPort (keep ran (by decide +kernel) data.norm)⟩
  obtain ⟨t, last, word⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateExecution.after_pack rest (relabel n.symm c) packed
    (source_memory (names := n) gPort (keep ran (by decide +kernel) gradient))
  have adjoints := CandidateTailSource.execute (machine rest) c t (pin last donor_layout.symm)
  have outPort : n.regions "out" = "out" := by decide +kernel
  have observed := relabel_mem n t "out" 0
  rw [outPort] at observed
  exact ⟨relabel n t, pin (ran.concat adjoints) tail_layout, observed.trans word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := withBf16Add rest
  obtain ⟨a, setup, projected⟩ := CandidateProjected.execute cfg s input
  obtain ⟨b, rotated, q, k⟩ := CandidateRotary.execute cfg a projected.query projected.key
  have prep := concatenate_prefix (body := body) (offset := 186) (count := 125) setup rotated
  have retained : CandidateProjected.Result b :=
    ⟨keep rotated (by decide +kernel) projected.query, keep rotated (by decide +kernel) projected.key,
      keep rotated (by decide +kernel) projected.norm, keep rotated (by decide +kernel) projected.heads,
      keep rotated (by decide +kernel) projected.output⟩
  obtain ⟨t, gradientRun, word⟩ := after_rotary rest b retained (keep prep (by decide +kernel) gradient) q k
  exact ⟨t, concatenate_tail (body := body) (offset := 311) prep gradientRun, word⟩

#axiomsClean after_rotary
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateExecution

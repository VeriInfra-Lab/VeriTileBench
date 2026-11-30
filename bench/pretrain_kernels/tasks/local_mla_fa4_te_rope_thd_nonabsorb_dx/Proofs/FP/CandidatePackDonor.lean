import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateProjected
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateScorePack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateDirectHeadProductSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidatePackDonor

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

open local_mla_fa4_te_rope_thd_nonabsorb_wgrad

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 4200000

private abbrev caps := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate.surfaceBody
private abbrev chunk (start count : Nat) := (body.drop start).take count


private abbrev keyCell (i : Nat) :=
  local_mla_fa4_absorb_varlen_dx.CandidateKeyValue.Key.outputWord (i % 1024)

private theorem products_layout :
    CandidateDirectHeadProductSource.slice CandidateDirectHeadProductSource.donor 311 4 ++
      CandidateDirectHeadProductSource.slice CandidateDirectHeadProductSource.donor 315 4 =
    CandidateDirectHeadProductSource.slice CandidateDirectHeadProductSource.donor 311 8 := rfl

attribute [local irreducible] relabel local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate in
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
structure Packed (s : State Word) : Prop where
  query : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s "candidate_vcat_7" Bool.true
  key : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s "candidate_vcat_8" Bool.false
  values : MemoryAs s "candidate_vbmm_3" 131072 (fun _ => bf plus16)
  norm : MemoryAs s "candidate_vto_copy_24" 32768 (fun _ => bf one16)
  output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] relabel local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate in
theorem execute (cfg : Algebra Word) (s : State Word) (data : local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateProjected.Result s)
    (qZero : ZeroMemory s "candidate_vadd_5" 65536) (kZero : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (backend cfg) caps (chunk 311 18) s t ∧ Packed t := by
  obtain ⟨a, heads, key, values⟩ := products cfg s data
  obtain ⟨b, qPack, query⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateScorePack.Query.execute cfg a
    (keep heads (by decide +kernel) data.query) (zero_keep heads (by decide +kernel) qZero)
  obtain ⟨t, kPack, keys⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateScorePack.Key.execute cfg b
    (keep qPack (by decide +kernel) key) (zero_keep (heads.concat qPack) (by decide +kernel) kZero)
  have pack := qPack.concat kPack
  have through := heads.concat pack
  exact ⟨t, pin through front_layout,
    ⟨local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.keep_score kPack (by decide +kernel) query,
      keys, keep pack (by decide +kernel) values, keep through (by decide +kernel) data.norm,
        keep through (by decide +kernel) data.output⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidatePackDonor

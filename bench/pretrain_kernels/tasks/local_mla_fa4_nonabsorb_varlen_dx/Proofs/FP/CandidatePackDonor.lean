import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateRotationFull
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateHeadProductSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePackedSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScorePack

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePacking
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidatePackDonor

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep zero_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append trace)
open local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking (moved_score keep_score)

noncomputable section
set_option maxRecDepth 35500
set_option maxHeartbeats 3600000

private abbrev body := local_mla_fa4_nonabsorb_varlen_wgrad.Kernels.candidate.surfaceBody
private abbrev bounds := local_mla_fa4_nonabsorb_varlen_wgrad.BufferBounds.bounds
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count
private abbrev chunk := slice body

private theorem adjacent (code : List ComputeStmt) (offset first last : Nat) :
    slice code offset first ++ slice code (offset + first) last = slice code offset (first + last) := by
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem moved_zero {s : State Word} {m : Renaming} {d r : RegionName} {n : Nat}
    (named : m.regions r = d) (data : ZeroMemory s r n) : ZeroMemory (relabel m s) d n := by
  intro i h
  obtain ⟨sign, word⟩ := data i h
  have atWord := relabel_mem m s r i
  rw [named] at atWord
  exact ⟨sign, atWord.trans word⟩

private abbrev headView := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource.names
private abbrev packView := local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePackedSource.names
private abbrev keyCell (i : Nat) :=
  local_mla_fa4_absorb_varlen_dx.CandidateKeyValue.Key.outputWord (i % 1024)

private theorem products (rest : Algebra Word) (s : State Word)
    (norm : MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => bf VeriTile.Triton.FP.NonAbsorbWideScore.one16))
    (weights : MemoryAs s "candidate_vto_copy_18" 524288 (fun i =>
      bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then VeriTile.Triton.FP.NonAbsorbWideScore.keyWord else plus16))) :
    ∃ t, Trace (backend rest) bounds (chunk 320 8) s t ∧
      MemoryAs t "candidate_vbmm" 131072 keyCell ∧
      MemoryAs t "candidate_vbmm_1" 131072 (fun _ => bf plus16) := by
  let M := backend rest
  let m := primitive rest
  let n := headView
  have nPort : n.regions "candidate_vto_copy_23" = "candidate_vto_copy_22" := by decide +kernel
  have wPort : n.regions "candidate_vto_copy_5" = "candidate_vto_copy_18" := by decide +kernel
  have sourceNorm := source_memory (names := n) nPort norm
  have sourceWeight := source_memory (names := n) wPort weights
  obtain ⟨a, kr, keys⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts.Keys.execute
    m Bool.false (relabel n.symm s) sourceNorm sourceWeight
  obtain ⟨b, vr, values⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts.Values.execute
    m Bool.false a (keep kr (by decide +kernel) sourceNorm) (keep kr (by decide +kernel) sourceWeight)
  have ran : Trace M local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource.former
      (slice local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource.donor 311 8) (relabel n.symm s) b :=
    pin (kr.concat vr) (adjacent local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource.donor 311 4 4)
  have kPort : n.regions "candidate_vbmm_2" = "candidate_vbmm" := by decide +kernel
  have vPort : n.regions "candidate_vbmm_3" = "candidate_vbmm_1" := by decide +kernel
  exact ⟨relabel n b, local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource.execute M s b ran,
    target_memory (names := n) kPort (keep vr (by decide +kernel) keys),
    target_memory (names := n) vPort values⟩

private theorem pack (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vbmm" 131072 keyCell)
    (qzero : ZeroMemory s "candidate_vcat_4" 65536) (kzero : ZeroMemory s "candidate_vcat_5" 8192) :
    ∃ t, Trace (backend rest) bounds (chunk 328 10) s t ∧
      ScoreWords t "candidate_vcat_6" Bool.true ∧ ScoreWords t "candidate_vcat_7" Bool.false := by
  let n := packView
  have qPort : n.regions "candidate_vmm_1" = "candidate_vmm_1" := by decide +kernel
  have kPort : n.regions "candidate_vbmm_5" = "candidate_vbmm" := by decide +kernel
  have qRot : n.symm.regions "candidate_vcat_4" = "candidate_vcat_4" := by decide +kernel
  have kRot : n.symm.regions "candidate_vcat_5" = "candidate_vcat_5" := by decide +kernel
  obtain ⟨a, qr, qwords⟩ := local_mla_fa4_absorb_varlen_dx.CandidateScorePack.Query.execute rest (relabel n.symm s)
    (source_memory (names := n) qPort query) (moved_zero qRot qzero)
  obtain ⟨b, kr, kwords⟩ := local_mla_fa4_absorb_varlen_dx.CandidateScorePack.Key.execute rest a
    (keep qr (by decide +kernel) (source_memory (names := n) kPort key))
    (zero_keep qr (by decide +kernel) (moved_zero kRot kzero))
  have joined := pin (qr.concat kr) (adjacent local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePackedSource.donor 336 5 5)
  have qOut : n.regions "candidate_vcat_7" = "candidate_vcat_6" := by decide +kernel
  have kOut : n.regions "candidate_vcat_8" = "candidate_vcat_7" := by decide +kernel
  exact ⟨relabel n b, local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePackedSource.execute (backend rest) s b joined,
    moved_score qOut (keep_score kr (by decide +kernel) qwords), moved_score kOut kwords⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 40960 (fun i =>
      bf (VeriTile.Triton.FP.NonAbsorbWideScore.initialLatent (decide (i % 320 < 256)))))
    (norm : MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => bf VeriTile.Triton.FP.NonAbsorbWideScore.one16))
    (weights : MemoryAs s "candidate_vto_copy_18" 524288 (fun i =>
      bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then VeriTile.Triton.FP.NonAbsorbWideScore.keyWord else plus16)))
    (output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16))
    (cosines : local_mla_fa4_absorb_varlen_dx.FiniteAngleCast.FiniteMemory s "candidate_vto_copy_14" 8192)
    (sines : local_mla_fa4_absorb_varlen_dx.FiniteAngleCast.FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (backend rest) bounds (chunk 250 88) s t ∧ local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.Packed t := by
  obtain ⟨a, rot, qzero, kzero⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateRotationFull.execute rest s query key cosines sines
  obtain ⟨b, dot, kCells, vCells⟩ := products rest a
    (keep rot (by decide +kernel) norm) (keep rot (by decide +kernel) weights)
  obtain ⟨t, packed, qWords, kWords⟩ := pack rest b
    (keep (rot.concat dot) (by decide +kernel) query) kCells
    (zero_keep dot (by decide +kernel) qzero) (zero_keep dot (by decide +kernel) kzero)
  have later := rot.concat (pin (dot.concat packed) (adjacent body 320 8 10))
  exact ⟨t, pin later (adjacent body 250 70 18), ⟨qWords, kWords, keep packed (by decide +kernel) vCells,
    keep later (by decide +kernel) output, keep later (by decide +kernel) norm⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidatePackDonor

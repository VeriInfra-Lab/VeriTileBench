import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateHeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProjectionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProjectionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateRotationFull
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateHeadProductSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePackedSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScorePack

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking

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

noncomputable section
set_option maxRecDepth 35500
set_option maxHeartbeats 3600000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count
private abbrev chunk := slice body

private theorem adjacent (code : List ComputeStmt) (offset first last : Nat) :
    slice code offset first ++ slice code (offset + first) last = slice code offset (first + last) := by
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem project_run (M : Algebra Word) (s t : State Word)
    (ran : Trace M CandidateProjectionSource.former
      (slice CandidateProjectionSource.donor 144 106) (relabel CandidateProjectionSource.names.symm s) t) :
    Trace M bounds (chunk 144 106) s (relabel CandidateProjectionSource.names t) := by
  let n := CandidateProjectionSource.names
  have donor : slice CandidateProjectionSource.donor 144 57 ++ slice CandidateProjectionSource.donor 201 49 =
      slice CandidateProjectionSource.donor 144 106 := adjacent CandidateProjectionSource.donor 144 57 49
  have target : chunk 144 57 ++ chunk 201 49 = chunk 144 106 := adjacent body 144 57 49
  have correspondence : ProgramCorrespondence n (slice CandidateProjectionSource.donor 144 106) (chunk 144 106) :=
    donor ▸ target ▸ CandidateProjectionSource.join CandidateProjectionSource.Part1.correspondence CandidateProjectionSource.Part2.correspondence
  have bound := donor ▸ append (CandidateProjectionSource.Part1.bounded M) (CandidateProjectionSource.Part2.bounded M)
  exact correspondence.transfer_trace M bounds s t ran.ran
    (trace M CandidateProjectionSource.former (sourceBounds n bounds) _ bound _ ran.safe)

private theorem moved_zero {s : State Word} {m : Renaming} {d r : RegionName} {n : Nat}
    (named : m.regions r = d) (data : ZeroMemory s r n) : ZeroMemory (relabel m s) d n := by
  intro i h
  obtain ⟨sign, word⟩ := data i h
  have atWord := relabel_mem m s r i
  rw [named] at atWord
  exact ⟨sign, atWord.trans word⟩

theorem moved_score {s : State Word} {m : Renaming} {d r : RegionName} {query : Bool}
    (named : m.regions r = d) (data : ScoreWords s r query) : ScoreWords (relabel m s) d query := by
  intro i h
  obtain ⟨word, read, shape⟩ := data i h
  have atWord := relabel_mem m s r i
  rw [named] at atWord
  exact ⟨word, atWord.trans read, shape⟩

theorem keep_score {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {query : Bool} (ran : Trace M b code s t)
    (unchanged : code.all (avoids r) = Bool.true) (data : ScoreWords s r query) : ScoreWords t r query := by
  intro i h
  obtain ⟨word, read, shape⟩ := data i h
  exact ⟨word, (preserved M r i code unchanged s t ran.ran).trans read, shape⟩

private abbrev headView := CandidateHeadProductSource.names
private abbrev packView := CandidatePackedSource.names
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
  have ran : Trace M CandidateHeadProductSource.former
      (slice CandidateHeadProductSource.donor 311 8) (relabel n.symm s) b :=
    pin (kr.concat vr) (adjacent CandidateHeadProductSource.donor 311 4 4)
  have kPort : n.regions "candidate_vbmm_2" = "candidate_vbmm" := by decide +kernel
  have vPort : n.regions "candidate_vbmm_3" = "candidate_vbmm_1" := by decide +kernel
  exact ⟨relabel n b, CandidateHeadProductSource.execute M s b ran,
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
  have joined := pin (qr.concat kr) (adjacent CandidatePackedSource.donor 336 5 5)
  have qOut : n.regions "candidate_vcat_7" = "candidate_vcat_6" := by decide +kernel
  have kOut : n.regions "candidate_vcat_8" = "candidate_vcat_7" := by decide +kernel
  exact ⟨relabel n b, CandidatePackedSource.execute (backend rest) s b joined,
    moved_score qOut (keep_score kr (by decide +kernel) qwords), moved_score kOut kwords⟩

structure Packed (s : State Word) : Prop where
  query : ScoreWords s "candidate_vcat_6" Bool.true
  key : ScoreWords s "candidate_vcat_7" Bool.false
  values : MemoryAs s "candidate_vbmm_1" 131072 (fun _ => bf plus16)
  output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  normalized : MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => bf VeriTile.Triton.FP.NonAbsorbWideScore.one16)

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds (body.take 338) s t ∧ Packed t := by
  let n := CandidateProjectionSource.names
  obtain ⟨a, seed, prepared⟩ := CandidateInput.execute rest s input
  obtain ⟨b, projected, words⟩ := CandidateHeadWords.project rest (relabel n.symm a) prepared.projection
  let b' := relabel n b
  have matrices := project_run (backend rest) a b projected
  have query : MemoryAs b' "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    target_memory (names := n) (by decide +kernel) words.query
  have key : MemoryAs b' "candidate_vmm_2" 40960 _ :=
    target_memory (names := n) (by decide +kernel) words.rawKey
  have norm : MemoryAs b' "candidate_vto_copy_22" 32768 _ :=
    target_memory (names := n) (by decide +kernel) words.normalized
  have head : MemoryAs b' "candidate_vto_copy_18" 524288 _ :=
    target_memory (names := n) (by decide +kernel) words.headWeights
  have output : MemoryAs b' "candidate_vto_copy_6" 524288 _ :=
    target_memory (names := n) (by decide +kernel) words.outputWeights
  obtain ⟨c, rot, qzero, kzero⟩ := CandidateRotationFull.execute rest b' query key
    (finite_keep matrices (by decide +kernel) prepared.cosines)
    (finite_keep matrices (by decide +kernel) prepared.sines)
  obtain ⟨d, headProducts, keyWord, valueWords⟩ := products rest c
    (keep rot (by decide +kernel) norm) (keep rot (by decide +kernel) head)
  obtain ⟨t, packRun, qwords, kwords⟩ := pack rest d
    (keep (rot.concat headProducts) (by decide +kernel) query) keyWord
    (zero_keep headProducts (by decide +kernel) qzero) (zero_keep headProducts (by decide +kernel) kzero)
  have useRemaining := headProducts.concat packRun
  have allLater := rot.concat useRemaining
  have first := concatenate_prefix (body := body) (offset := 144) (count := 106) seed matrices
  have first := concatenate_prefix (body := body) (offset := 250) (count := 70) first rot
  have first := concatenate_prefix (body := body) (offset := 320) (count := 8) first headProducts
  have ran := concatenate_prefix (body := body) (offset := 328) (count := 10) first packRun
  exact ⟨t, ran, ⟨qwords, kwords, keep packRun (by decide +kernel) valueWords,
    keep allLater (by decide +kernel) output, keep allLater (by decide +kernel) norm⟩⟩

#axiomsClean products
#axiomsClean pack
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking

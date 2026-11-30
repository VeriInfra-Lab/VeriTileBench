import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidatePreparationSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateProjectionSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateProjectionSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateProjectionSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateProjectionSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateTail
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open StandardPack (Head16 keep16)
open DonorCandidateScores (at_query)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 13500000
attribute [local irreducible] relabel

private abbrev cfg (rest : Algebra Word) := withKeyWidth (Models.candidateSeed rest)
private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev slice (prog : List ComputeStmt) (i n : Nat) := (prog.drop i).take n
private abbrev p := CandidatePreparationSource.names
private abbrev v := CandidateProjectionSource.names
private abbrev r := CandidateReverseSource.names

private theorem inputs_at {s : State Word} (data : Inputs s) : Inputs (relabel p.symm s) :=
  ⟨source_memory (names := p) (by decide +kernel) data.tokens,
   source_memory (names := p) (by decide +kernel) data.queryProjection,
   source_memory (names := p) (by decide +kernel) data.queryGamma,
   source_memory (names := p) (by decide +kernel) data.queryHeads,
   source_memory (names := p) (by decide +kernel) data.keyProjection,
   source_memory (names := p) (by decide +kernel) data.keyGamma,
   source_memory (names := p) (by decide +kernel) data.keyHeads,
   source_memory (names := p) (by decide +kernel) data.outputWeights,
   source_memory (names := p) (by decide +kernel) data.sink⟩

private theorem rotary_layout (prog : List ComputeStmt) :
    slice prog 186 64 ++ (slice prog 250 51 ++ (slice prog 301 8 ++ slice prog 309 10)) =
      slice prog 186 133 := by
  unfold slice
  rw [← List.drop_drop (i := 8) (j := 301), ← List.take_add]
  rw [← List.drop_drop (i := 51) (j := 250), ← List.take_add]
  rw [← List.drop_drop (i := 64) (j := 186), ← List.take_add]

private theorem rotary_transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M CandidateProjectionSource.former (slice CandidateProjectionSource.donor 186 133)
      (relabel v.symm s) t) : Trace M bounds (slice body 186 133) s (relabel v t) := by
  open CandidateProjectionSource in
    have bind := join Part3.correspondence
      (join Part4.correspondence (join Part5.correspondence Part6.correspondence))
    have fits := append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (Part6.bounded M)))
    have source : ProgramCorrespondence names (slice donor 186 133) (slice target 186 133) :=
      rotary_layout donor ▸ rotary_layout target ▸ bind
    exact source.transfer_trace M bounds s t ran.ran
      (VeriTile.Triton.FP.AbsorbCandidateBounds.trace M former (sourceBounds names limits) _
        (rotary_layout donor ▸ fits) _ ran.safe)

private theorem source_layout :
    slice CandidateProjectionSource.donor 186 25 ++
      (slice CandidateProjectionSource.donor 211 45 ++
        (slice CandidateProjectionSource.donor 256 45 ++
          (slice CandidateProjectionSource.donor 301 8 ++ slice CandidateProjectionSource.donor 309 10))) =
        slice CandidateProjectionSource.donor 186 133 := rfl

private theorem front_piece :
    slice CandidatePreparationSource.donor 0 186 =
      CandidatePreparationSource.donor.take 186 := rfl

private theorem output_layout : slice body 319 253 = body.drop 319 := rfl

private theorem base_tail_layout :
    slice CandidateReverseSource.donor 274 36 ++ (slice CandidateReverseSource.donor 310 76 ++
      CandidateReverseSource.donor.drop 386) = slice CandidateReverseSource.donor 274 253 := rfl

private theorem packed (rest : Algebra Word) (s : State Word) (data : DonorCandidateProjection.Result s)
    (start : State Word) (pinned : start = relabel p s) :
    ∃ t, Trace (Models.candidateBackend rest) bounds (slice body 186 133) start t ∧
      Head16 t "candidate_vcat_2" 393216 Bool.true ∧
      Head16 t "candidate_vcat_3" 393216 Bool.false ∧
      MemoryAs t "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  let input := relabel v.symm start
  let M := primitive (cfg rest)
  have lower {port dest : RegionName} {n : Nat} {word : Nat → Cell Word}
      (name : v.regions port = dest) (source : p.regions port = dest)
      (read : MemoryAs s port n word) : MemoryAs input port n word := by
    apply source_memory (names := v) name
    rw [pinned]
    exact target_memory (names := p) source read
  have normalized : MemoryAs input "candidate_vto_copy_23" 65536 (fun _ => bf one16) := by
    apply source_memory (names := v) (by decide +kernel : v.regions "candidate_vto_copy_23" = "candidate_vto_copy_24")
    rw [pinned]
    exact target_memory (names := p) (by decide +kernel) data.normalizedKey
  have headKey : MemoryAs input "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then VeriTile.Triton.FP.NonAbsorbWideScore.keyWord else plus16)) := by
    apply source_memory (names := v) (by decide +kernel : v.regions "candidate_vto_copy_5" = "candidate_vto_copy_20")
    rw [pinned]
    exact target_memory (names := p) (by decide +kernel) data.keyHeads
  have query := lower (dest := "candidate_vmm_1") (by decide +kernel) (by decide +kernel) data.query
  have key := lower (dest := "candidate_vmm_2") (by decide +kernel) (by decide +kernel) data.key
  obtain ⟨a, angleRun, angles⟩ := StandardAngles.execute (withSincos (cfg rest)) input
  obtain ⟨b, rotateQ, qZero, angles⟩ := StandardRotary.query (cfg rest) a angles
    (keep angleRun (by decide +kernel) query)
  obtain ⟨c, rotateK, kZero⟩ := StandardRotary.key (cfg rest) b angles
    (keep (angleRun.concat rotateQ) (by decide +kernel) key)
  have through := angleRun.concat (rotateQ.concat rotateK)
  obtain ⟨d, products, keys, values⟩ := local_mla_fa4_te_rope_nonabsorb_fwd.CandidateHeadProducts.execute
    M c (keep through (by decide +kernel) normalized) (keep through (by decide +kernel) headKey)
  obtain ⟨t, pack, q, k⟩ := StandardPack.concat M d
    (keep (through.concat products) (by decide +kernel) query) keys
    (zero_keep (rotateK.concat products) (by decide +kernel) qZero)
    (zero_keep products (by decide +kernel) kZero)
  have ran := pin (angleRun.concat (rotateQ.concat (rotateK.concat (products.concat pack)))) source_layout
  exact ⟨relabel v t, rotary_transport (Models.candidateBackend rest) start t ran,
    at_query (m := v) (by decide +kernel) q, at_query (m := v) (by decide +kernel) k,
    target_memory (names := v) (by decide +kernel) (keep pack (by decide +kernel) values)⟩

private theorem reverse (rest : Algebra Word) (s : State Word)
    (q : Head16 s "candidate_vcat_2" 393216 Bool.true)
    (k : Head16 s "candidate_vcat_3" 393216 Bool.false)
    (vWords : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16))
    (outWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16))
    (latent : MemoryAs s "candidate_vto_copy_24" 65536 (fun _ => bf one16))
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (Models.candidateBackend rest) bounds (body.drop 319) s t ∧ t.mem "out" 0 = bf plus16 := by
  let seed := relabel r.symm s
  let old := Models.candidateDonor rest
  have q' := at_query (m := r.symm) (by decide +kernel : r.symm.regions "candidate_vcat_2" = "candidate_vcat_2") q
  have k' := at_query (m := r.symm) (by decide +kernel : r.symm.regions "candidate_vcat_3" = "candidate_vcat_3") k
  obtain ⟨a, dot, wide, scores⟩ := DonorCandidateScores.first rest seed q' k'
  have saved : DonorCandidateProbabilities.Scores a :=
    ⟨scores,
     keep dot (by decide +kernel)
       (source_memory (names := r) (by decide +kernel : r.regions "candidate_vbmm_1" = "candidate_vbmm_3") vWords),
     keep16 dot (by decide +kernel) q', keep16 dot (by decide +kernel) k',
     keep dot (by decide +kernel) (source_memory (names := r) (by decide +kernel) outWeights),
     keep dot (by decide +kernel) (source_memory (names := r) (by decide +kernel) latent), wide⟩
  obtain ⟨b, probs, prepared⟩ := DonorCandidateProbabilities.execute
    (local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured old) a saved
    (keep dot (by decide +kernel) (source_memory (names := r) (by decide +kernel) upstream))
  obtain ⟨t, last, value⟩ := DonorCandidateTail.execute old b prepared
  rw [← Models.candidate_donor rest] at dot
  have ran := pin (dot.concat (probs.concat last)) base_tail_layout
  rw [Models.candidate_donor rest] at ran
  have done := CandidateReverseSource.execute (Models.candidateBackend rest) s t ran
  exact ⟨relabel r t, pin done output_layout, (relabel_mem r t "out" 0).trans value⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (i : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (Models.candidateBackend rest) bounds body s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := Models.candidateBackend rest
  obtain ⟨start, prep, data⟩ := DonorCandidateProjection.execute rest (relabel p.symm s) (inputs_at i)
  let a := relabel p start
  have first := CandidatePreparationSource.execute M s start (pin prep front_piece.symm)
  obtain ⟨b, rotations, q, k, values⟩ := packed rest start data a rfl
  have prefixRun : Trace M bounds (body.take 186) s a := first
  have run := concatenate_prefix (body := body) (offset := 186) (count := 133) prefixRun rotations
  obtain ⟨t, tail, result⟩ := reverse rest b q k values
    (keep rotations (by decide +kernel) (target_memory (names := p) (by decide +kernel) data.outputWeights))
    (keep rotations (by decide +kernel) (target_memory (names := p) (by decide +kernel) data.normalizedKey))
    (keep run (by decide +kernel) gradient)
  exact ⟨t, concatenate_tail (body := body) (offset := 319) run tail, result⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.CandidateExecution

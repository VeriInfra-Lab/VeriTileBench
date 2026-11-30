import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceCastWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceCastPreludeSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceOutputCastSource.Slice

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 2400000

private abbrev body := Kernels.original.surfaceBody
private abbrev bounds := BufferBounds.bounds

private theorem layout : (body.take 70) ++ (body.drop 70 |>.take 5) = body.take 75 := by
  simpa only [← List.take_add]

private theorem at_input {s : State Word} (input : Inputs s) :
    Inputs (relabel ReferenceCastPreludeSource.names.symm s) :=
  ⟨source_memory rfl input.input, source_memory rfl input.queryProjection,
    source_memory rfl input.queryGain, source_memory rfl input.queryHeads,
    source_memory rfl input.keyProjection, source_memory rfl input.keyGain,
    source_memory rfl input.keyHeads, source_memory rfl input.outputWeight⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds (body.take 75) s t ∧
      ReferenceCastWords.KeyPending t ∧ MemoryAs t "vto_copy_6" 524288 (fun _ => bf plus16) := by
  let p := ReferenceCastPreludeSource.names
  let o := ReferenceOutputCastSource.names
  let M := backend rest
  obtain ⟨a, b, first, middle, ready⟩ := ReferenceCastWords.prepare rest (relabel p.symm s) (at_input input)
  have joined : Trace M ReferenceCastPreludeSource.former
      (ReferenceCastPreludeSource.slice ReferenceCastPreludeSource.donor 0 70) (relabel p.symm s) b :=
    pin (first.concat middle) (by
      change ReferenceCastPreludeSource.donor.take 50 ++ (ReferenceCastPreludeSource.donor.drop 50).take 20 =
        ReferenceCastPreludeSource.donor.take 70
      exact List.take_add.symm)
  have prep := ReferenceCastPreludeSource.execute M s b joined
  let stage := relabel p b
  have raw : MemoryAs (relabel o.symm stage) "vmul_6" 524288 _ :=
    source_memory (names := o) rfl (target_memory (names := p) rfl ready.output)
  obtain ⟨c, out, output⟩ := ReferenceCastWords.output_cast rest (relabel o.symm stage) raw
  have cast := ReferenceOutputCastSource.Slice.execute M stage c out
  have carry : ∀ {r : RegionName} {n : Nat} {word : Nat → Cell Word},
      p.regions r = r → ((body.drop 70).take 5).all
        (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r) = Bool.true →
      MemoryAs b r n word → MemoryAs (relabel o c) r n word :=
    fun named unchanged data => keep cast unchanged (target_memory (names := p) named data)
  have facts : ReferenceCastWords.KeyPending (relabel o c) :=
    ⟨carry rfl (by decide +kernel) ready.input, carry rfl (by decide +kernel) ready.queryProjection,
      carry rfl (by decide +kernel) ready.queryGain, carry rfl (by decide +kernel) ready.queryHeads,
      carry rfl (by decide +kernel) ready.keyProjection, carry rfl (by decide +kernel) ready.keyGain,
      carry rfl (by decide +kernel) ready.keyHeads, carry rfl (by decide +kernel) ready.output⟩
  exact ⟨relabel o c, pin (prep.concat cast) layout, facts, target_memory (names := o) rfl output⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceProjection

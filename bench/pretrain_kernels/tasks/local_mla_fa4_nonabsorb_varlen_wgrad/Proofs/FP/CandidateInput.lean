import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceCastWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateCastPreludeSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateDelayedCastSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullGeometry
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProjectionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateInput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 2700000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev p := CandidateCastPreludeSource.names
abbrev names := CandidateProjectionSource.names

structure Ready (s : State Word) : Prop where
  projection : Prepared "candidate_" (relabel names.symm s)
  cosines : FiniteMemory s "candidate_vto_copy_14" 8192
  sines : FiniteMemory s "candidate_vto_copy_15" 8192

private theorem input_at {s : State Word} (input : Inputs s) : Inputs (relabel p.symm s) :=
  ⟨source_memory (names := p) (by decide +kernel) input.input,
    source_memory (names := p) (by decide +kernel) input.queryProjection,
    source_memory (names := p) (by decide +kernel) input.queryGain,
    source_memory (names := p) (by decide +kernel) input.queryHeads,
    source_memory (names := p) (by decide +kernel) input.keyProjection,
    source_memory (names := p) (by decide +kernel) input.keyGain,
    source_memory (names := p) (by decide +kernel) input.keyHeads,
    source_memory (names := p) (by decide +kernel) input.outputWeight⟩

private theorem carry_into_projection {M : Algebra Word} {a b : State Word}
    {code : List ComputeStmt} {origin dest port : RegionName} {n : Nat} {cells : Nat → Cell Word}
    (work : Trace M caps code (relabel p a) b)
    (old : p.regions origin = port) (new : names.regions dest = port)
    (unchanged : code.all (avoids port) = Bool.true)
    (data : MemoryAs a origin n cells) : MemoryAs (relabel names.symm b) dest n cells :=
  source_memory (names := names) new (keep work unchanged (target_memory (names := p) old data))

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) caps (body.take 144) s t ∧ Ready t := by
  let M := backend rest
  let k := CandidateDelayedCastSource.names
  obtain ⟨a, original, data, output⟩ := ReferenceProjection.execute rest (relabel p.symm s) (input_at input)
  have seeded := CandidateCastPreludeSource.execute M s a original
  let seed := relabel p a
  obtain ⟨center, rotated, cosines, sines⟩ := FullGeometry.execute rest seed
  have keyRaw : MemoryAs center "candidate_vmul_5" 524288 _ :=
    keep rotated (by decide +kernel)
      (target_memory (names := p) (by decide +kernel : p.regions "vmul_5" = "candidate_vmul_5") data.keyHeads)
  have readKey : k.regions "vmul_5" = "candidate_vmul_5" := by decide +kernel
  obtain ⟨c, keys, results⟩ := ReferenceCastWords.key_cast rest (relabel k.symm center)
    (source_memory (names := k) readKey keyRaw)
  have filled := CandidateDelayedCastSource.Slice.execute M center c keys
  let t := relabel k c
  have throughGeometry := concatenate_prefix (body := body) (offset := 75) (count := 64) seeded rotated
  have throughKey := concatenate_prefix (body := body) (offset := 139) (count := 5) throughGeometry filled
  have work := rotated.concat filled
  have keyPort : k.regions "vto_copy_5" = "candidate_vto_copy_18" := by decide +kernel
  have fromKey : names.regions "candidate_vto_copy_5" = "candidate_vto_copy_18" := by decide +kernel
  have restore := source_memory (names := names) fromKey (target_memory (names := k) keyPort results)
  have packed : Prepared "candidate_" (relabel names.symm t) :=
    ⟨carry_into_projection work (by decide +kernel : p.regions "input0" = "input0")
        (by decide +kernel) (by decide +kernel) data.input,
      carry_into_projection work (by decide +kernel : p.regions "vto_copy" = "candidate_vto_copy")
        (by decide +kernel) (by decide +kernel) data.queryProjection,
      carry_into_projection work (by decide +kernel : p.regions "vto_copy_1" = "candidate_vto_copy_1")
        (by decide +kernel) (by decide +kernel) data.queryGain,
      carry_into_projection work (by decide +kernel : p.regions "vto_copy_2" = "candidate_vto_copy_2")
        (by decide +kernel) (by decide +kernel) data.queryHeads,
      carry_into_projection work (by decide +kernel : p.regions "vto_copy_3" = "candidate_vto_copy_3")
        (by decide +kernel) (by decide +kernel) data.keyProjection,
      carry_into_projection work (by decide +kernel : p.regions "vto_copy_4" = "candidate_vto_copy_4")
        (by decide +kernel) (by decide +kernel) data.keyGain, restore,
      carry_into_projection work (by decide +kernel : p.regions "vto_copy_6" = "candidate_vto_copy_6")
        (by decide +kernel) (by decide +kernel) output⟩
  exact ⟨t, throughKey, ⟨packed,
    finite_keep filled (by decide +kernel) cosines,
    finite_keep filled (by decide +kernel) sines⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateInput

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateInitialSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateEarlyKeyCastSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateDirectProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateHeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateProjected

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent one16 keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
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
private abbrev p := CandidateInitialSource.names
abbrev names := CandidateDirectProjectionSource.names

structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  norm : MemoryAs s "candidate_vto_copy_24" 32768 (fun _ => bf one16)
  heads : MemoryAs s "candidate_vto_copy_20" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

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
    ∃ t, Trace (backend rest) caps (body.take 186) s t ∧ Result t := by
  let M := backend rest
  let k := CandidateEarlyKeyCastSource.names
  obtain ⟨a, original, data, output⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceProjection.execute rest (relabel p.symm s) (input_at input)
  have seeded := CandidateInitialSource.execute M s a original
  let seed := relabel p a
  have rawPort : p.regions "vmul_5" = "candidate_vmul_5" := by decide +kernel
  have keyRaw := target_memory (names := p) rawPort data.keyHeads
  have readKey : k.regions "vmul_5" = "candidate_vmul_5" := by decide +kernel
  obtain ⟨c, keys, results⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords.key_cast rest (relabel k.symm seed)
    (source_memory (names := k) readKey keyRaw)
  have work := CandidateEarlyKeyCastSource.Slice.execute M seed c keys
  let t := relabel k c
  have throughKey := concatenate_prefix (body := body) (offset := 75) (count := 5) seeded work
  have keyPort : k.regions "vto_copy_5" = "candidate_vto_copy_20" := by decide +kernel
  have fromKey : names.regions "candidate_vto_copy_5" = "candidate_vto_copy_20" := by decide +kernel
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
  obtain ⟨r, run, observed⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadWords.project rest (relabel names.symm t) packed
  have project := CandidateDirectProjectionSource.execute M t r run
  have boundQuery : names.regions "candidate_vmm_1" = "candidate_vmm_1" := by decide +kernel
  have boundKey : names.regions "candidate_vmm_2" = "candidate_vmm_2" := by decide +kernel
  have boundNorm : names.regions "candidate_vto_copy_21" = "candidate_vto_copy_24" := by decide +kernel
  have boundHeads : names.regions "candidate_vto_copy_5" = "candidate_vto_copy_20" := by decide +kernel
  have boundOut : names.regions "candidate_vto_copy_6" = "candidate_vto_copy_6" := by decide +kernel
  exact ⟨relabel names r, concatenate_prefix (body := body) (offset := 80) (count := 106) throughKey project,
    ⟨target_memory (names := names) boundQuery observed.query, target_memory (names := names) boundKey observed.rawKey,
      target_memory (names := names) boundNorm observed.normalized, target_memory (names := names) boundHeads observed.headWeights,
      target_memory (names := names) boundOut observed.outputWeights⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateProjected

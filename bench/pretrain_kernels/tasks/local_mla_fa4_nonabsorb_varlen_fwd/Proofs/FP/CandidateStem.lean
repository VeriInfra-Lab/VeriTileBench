import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateGeometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.QueryRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateStem

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent one16 keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Prepared Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open CandidateSource (slice donorBody targetBody limits names)

noncomputable section
set_option maxRecDepth 29500
set_option maxHeartbeats 16000000

abbrev QueryWords (s : State Word) :=
  MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

abbrev RawKeyWords (s : State Word) :=
  MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))

abbrev NormalizedKeys (s : State Word) :=
  MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16)

abbrev HeadWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))

abbrev OutputWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

structure Projected (s : State Word) : Prop where
  query : QueryWords s
  rawKey : RawKeyWords s
  normalized : NormalizedKeys s
  headWeights : HeadWeights s
  outputWeights : OutputWeights s
  cosine : MemoryAs s "candidate_vto_copy_14" 32 (fun _ => bf CandidateGeometry.cosine)
  sine : MemoryAs s "candidate_vto_copy_15" 32 (fun _ => bf CandidateGeometry.sine)

private theorem at_source {s : State Word} (p : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) rfl p.input,
    source_memory (names := names) rfl p.queryProjection,
    source_memory (names := names) rfl p.queryGain,
    source_memory (names := names) rfl p.queryHeads,
    source_memory (names := names) rfl p.keyProjection,
    source_memory (names := names) rfl p.keyGain,
    source_memory (names := names) rfl p.keyHeads,
    source_memory (names := names) rfl p.outputWeight⟩

private abbrev packedPorts : List RegionName :=
  ["input0", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2",
    "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6"]

private theorem after_geometry {A : Algebra Word} {p s : State Word} {code : List ComputeStmt}
    (ran : Trace A limits code (relabel names p) s) (values : Prepared "candidate_" p)
    (check : packedPorts.all (fun r => code.all (avoids r)) = Bool.true) :
    Prepared "candidate_" (relabel names.symm s) := by
  have read {r : RegionName} {n : Nat} {cells : Nat → Cell Word}
      (occupies : names.regions r ∈ packedPorts) (observed : MemoryAs p r n cells) :
      MemoryAs (relabel names.symm s) r n cells :=
    source_memory (names := names) rfl
      (keep ran (List.all_eq_true.mp check _ occupies) (target_memory (names := names) rfl observed))
  exact ⟨read (by decide +kernel) values.input, read (by decide +kernel) values.queryProjection,
    read (by decide +kernel) values.queryGain, read (by decide +kernel) values.queryHeads,
    read (by decide +kernel) values.keyProjection, read (by decide +kernel) values.keyGain,
    read (by decide +kernel) values.keyHeads, read (by decide +kernel) values.outputWeight⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 250) s t ∧ Projected t := by
  let A := backend rest
  let M := primitive rest
  let base := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)
  obtain ⟨a, initial, data⟩ := ProjectionRun.candidate base Bool.false (relabel names.symm s) (at_source input)
  have seeds := CandidateSource.Projection.transport A s a initial
  obtain ⟨b, geometry, cosine, sine⟩ := CandidateGeometry.execute rest (relabel names a)
  have prepared := after_geometry geometry data (by decide +kernel)
  obtain ⟨q, qRan, query⟩ := QueryRun.candidate M Bool.false (relabel names.symm b) prepared
  obtain ⟨k, kRan, rawKey, normalized⟩ := KeyRun.candidate M Bool.false q
    (keep qRan (by decide +kernel) prepared.input)
    (keep qRan (by decide +kernel) prepared.keyProjection)
    (keep qRan (by decide +kernel) prepared.keyGain)
  have queryRun := CandidateSource.Query.transport A b q qRan
  have keyRun := CandidateSource.Key.transport A (relabel names q) k ((relabel_inverse names.symm q).symm ▸ kRan)
  have stem := queryRun.concat keyRun
  have at144 := concatenate_prefix (body := targetBody) (offset := 80) (count := 64) seeds geometry
  have at201 := concatenate_prefix (body := targetBody) (offset := 144) (count := 57) at144 queryRun
  have at250 := concatenate_prefix (body := targetBody) (offset := 201) (count := 49) at201 keyRun
  have matrices := qRan.concat kRan
  exact ⟨relabel names k, at250,
    ⟨target_memory (names := names) rfl (keep kRan (by decide +kernel) query),
      target_memory (names := names) rfl rawKey, target_memory (names := names) rfl normalized,
      target_memory (names := names) rfl (keep matrices (by decide +kernel) prepared.keyHeads),
      target_memory (names := names) rfl (keep matrices (by decide +kernel) prepared.outputWeight),
      keep stem (by decide +kernel) cosine, keep stem (by decide +kernel) sine⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateStem


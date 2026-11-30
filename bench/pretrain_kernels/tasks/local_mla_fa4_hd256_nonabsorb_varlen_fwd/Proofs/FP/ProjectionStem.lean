import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.KeyNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionStem

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16 oldCausalWord keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry (narrow cosine sine)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev oldBody := Kernels.original.surfaceBody
private abbrev newBody := Kernels.candidate.surfaceBody
private abbrev model (rest : Algebra Word) := backend (GeometryBackend.geometricInput rest)

private theorem keep {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName}
    {n : Nat} {word : Nat → Cell Word} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs a r n word) :
    MemoryAs b r n word :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)

private abbrev region (scratchPrefix base : String) : RegionName := ⟨scratchPrefix ++ base⟩

structure Projected (scratchPrefix : String) (s : State Word) : Prop where
  query : MemoryAs s (region scratchPrefix "vmm_1") 262144 QueryProjection.values
  key : MemoryAs s (region scratchPrefix "vmm_2") 40960 KeyNormalization.keyWords
  keyNorm : MemoryAs s (region scratchPrefix "vto_copy_21") 32768 (fun _ => bf one16)
  keyHeads : MemoryAs s (region scratchPrefix "vto_copy_5") 917504
    (fun i => bf (if i / 256 % 448 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  output : MemoryAs s (region scratchPrefix "vto_copy_6") 1048576 (fun _ => bf plus16)

theorem original (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (model rest) limits (oldBody.take 288) s t ∧
      Projected "" t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow cosine)) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow sine)) ∧
      MemoryAs t "vwhere" 128 (fun i => bf (oldCausalWord i)) := by
  let M := GeometryBackend.geometricInput rest
  obtain ⟨a, earlier, prepared, cos, sin, mask⟩ := ReferencePrefix.execute rest s input
  obtain ⟨b, query, queryWords⟩ := QueryProjection.original M a prepared
  have carried : ProjectionPrefix.Prepared "" b :=
    ⟨keep query (by decide +kernel) prepared.tokens, keep query (by decide +kernel) prepared.queryWeights,
     keep query (by decide +kernel) prepared.queryNorm, keep query (by decide +kernel) prepared.queryHeads,
     keep query (by decide +kernel) prepared.keyWeights, keep query (by decide +kernel) prepared.keyNorm,
     keep query (by decide +kernel) prepared.keyHeads, keep query (by decide +kernel) prepared.outputWeights⟩
  obtain ⟨t, key, raw, norm⟩ := KeyNormalization.original M b carried
  have at239 := concatenate_prefix (body := oldBody) (offset := 182) (count := 57) earlier query
  have at288 := concatenate_prefix (body := oldBody) (offset := 239) (count := 49) at239 key
  have tail := query.concat key
  exact ⟨t, at288, ⟨keep key (by decide +kernel) queryWords, raw, norm,
    keep key (by decide +kernel) carried.keyHeads, keep key (by decide +kernel) carried.outputWeights⟩,
    keep tail (by decide +kernel) cos, keep tail (by decide +kernel) sin, keep tail (by decide +kernel) mask⟩

theorem candidate (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (model rest) limits (newBody.take 250) s t ∧
      Projected "candidate_" t ∧
      MemoryAs t "candidate_vto_copy_14" 32 (fun _ => bf (local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.cosine)) ∧
      MemoryAs t "candidate_vto_copy_15" 32 (fun _ => bf (local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.sine)) := by
  let M := GeometryBackend.geometricInput rest
  obtain ⟨a, earlier, prepared, cos, sin⟩ := Geometry.candidatePrefix rest s input
  obtain ⟨b, query, queryWords⟩ := QueryProjection.candidate M a prepared
  have carried : ProjectionPrefix.Prepared "candidate_" b :=
    ⟨keep query (by decide +kernel) prepared.tokens, keep query (by decide +kernel) prepared.queryWeights,
     keep query (by decide +kernel) prepared.queryNorm, keep query (by decide +kernel) prepared.queryHeads,
     keep query (by decide +kernel) prepared.keyWeights, keep query (by decide +kernel) prepared.keyNorm,
     keep query (by decide +kernel) prepared.keyHeads, keep query (by decide +kernel) prepared.outputWeights⟩
  obtain ⟨t, key, raw, norm⟩ := KeyNormalization.candidate M b carried
  have at201 := concatenate_prefix (body := newBody) (offset := 144) (count := 57) earlier query
  have at250 := concatenate_prefix (body := newBody) (offset := 201) (count := 49) at201 key
  have tail := query.concat key
  exact ⟨t, at250, ⟨keep key (by decide +kernel) queryWords, raw, norm,
    keep key (by decide +kernel) carried.keyHeads, keep key (by decide +kernel) carried.outputWeights⟩,
    keep tail (by decide +kernel) cos, keep tail (by decide +kernel) sin⟩

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionStem


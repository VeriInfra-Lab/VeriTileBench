import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.RotaryExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceKeyHeads

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.RotaryStem

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16 headLane oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive cosine_finite sine_finite)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry (narrow cosine sine)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open QueryHeadWords (HeadZeros)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 13000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev oldBody := Kernels.original.surfaceBody
private abbrev newBody := Kernels.candidate.surfaceBody
private abbrev model (rest : Algebra Word) := backend (GeometryBackend.geometricInput rest)

private theorem keep {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName}
    {n : Nat} {word : Nat → Cell Word} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs a r n word) :
    MemoryAs b r n word :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)

abbrev referenceHeads (i : Nat) := bf (headLane Bool.false (decide (i % 448 = 0)))

structure Reference (s : State Word) : Prop where
  query : MemoryAs s "vmm_1" 262144 QueryProjection.values
  keyHeads : MemoryAs s "vmm_3" 458752 referenceHeads
  queryRotated : HeadZeros s "vcat_4" 8192 64
  keyRotated : ZeroMemory s "vcat_5" 64
  output : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)
  mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))

structure Candidate (s : State Word) : Prop where
  projected : ProjectionStem.Projected "candidate_" s
  queryRotated : HeadZeros s "candidate_vcat_4" 8192 64
  keyRotated : ZeroMemory s "candidate_vcat_5" 64

private theorem preserve_head_zeros {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {stride lanes : Nat} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (input : HeadZeros a r stride lanes) :
    HeadZeros b r stride lanes := by
  intro head lane
  obtain ⟨sign, word⟩ := input head lane
  exact ⟨sign, (preserved M r _ code frame a b walk.ran).trans word⟩

theorem original (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (model rest) limits (oldBody.take 366) s t ∧ Reference t := by
  let M := GeometryBackend.geometricInput rest
  let cw := narrow cosine
  let sw := narrow sine
  have cosFinite (_ : Nat) (_ : True) : ∃ sign magnitude, cw.decode = .finite sign magnitude :=
    cosine_finite (q := 0) (by decide +kernel)
  have sinFinite (_ : Nat) (_ : True) : ∃ sign magnitude, sw.decode = .finite sign magnitude :=
    sine_finite (q := 0) (by decide +kernel)
  obtain ⟨a, prior, projected, c, w, mask⟩ := ProjectionStem.original rest s input
  obtain ⟨b, headDot, _, headWords⟩ := ReferenceKeyHeads.execute (primitive M) limits a
    projected.keyNorm projected.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨k, rotateQuery, qZero, _⟩ := QueryHeadRun.Query.execute M b
    (keep headDot (by decide +kernel) projected.query) (fun _ => cw) (fun _ => sw)
    (keep headDot (by decide +kernel) c) (keep headDot (by decide +kernel) w)
    (fun i _ => cosFinite i trivial) (fun i _ => sinFinite i trivial)
  have both := headDot.concat rotateQuery
  obtain ⟨t, rotateKey, kZero⟩ := RotaryExecution.originalKey M k
    (keep both (by decide +kernel) (fun i h => projected.key i (by omega : i < 40960)))
    (fun _ => cw) (fun _ => sw) (keep both (by decide +kernel) c) (keep both (by decide +kernel) w)
    (fun i _ => cosFinite i trivial) (fun i _ => sinFinite i trivial)
  have at296 := concatenate_prefix (body := oldBody) (offset := 288) (count := 8) prior headDot
  have at331 := concatenate_prefix (body := oldBody) (offset := 296) (count := 35) at296 rotateQuery
  have at366 := concatenate_prefix (body := oldBody) (offset := 331) (count := 35) at331 rotateKey
  have tail := both.concat rotateKey
  exact ⟨t, at366, ⟨keep tail (by decide +kernel) projected.query,
    keep (rotateQuery.concat rotateKey) (by decide +kernel) headWords,
    preserve_head_zeros rotateKey (by decide +kernel) qZero, kZero,
    keep tail (by decide +kernel) projected.output, keep tail (by decide +kernel) mask⟩⟩

theorem candidate (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (model rest) limits (newBody.take 320) s t ∧ Candidate t := by
  let M := GeometryBackend.geometricInput rest
  let cw := local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.cosine
  let sw := local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.sine
  have cosFinite (_ : Nat) (_ : True) : ∃ sign magnitude, cw.decode = .finite sign magnitude :=
    cosine_finite (q := 0) (by decide +kernel)
  have sinFinite (_ : Nat) (_ : True) : ∃ sign magnitude, sw.decode = .finite sign magnitude :=
    sine_finite (q := 0) (by decide +kernel)
  obtain ⟨a, prior, projected, c, w⟩ := ProjectionStem.candidate rest s input
  obtain ⟨b, rotateQuery, qZero⟩ := RotaryExecution.candidateQuery M a projected.query
    (fun _ => cw) (fun _ => sw) c w (fun i _ => cosFinite i trivial) (fun i _ => sinFinite i trivial)
  obtain ⟨t, rotateKey, kZero⟩ := RotaryExecution.candidateKey M b
    (keep rotateQuery (by decide +kernel) (fun i h => projected.key i (by omega : i < 40960)))
    (fun _ => cw) (fun _ => sw)
    (keep rotateQuery (by decide +kernel) c) (keep rotateQuery (by decide +kernel) w)
    (fun i _ => cosFinite i trivial) (fun i _ => sinFinite i trivial)
  have at285 := concatenate_prefix (body := newBody) (offset := 250) (count := 35) prior rotateQuery
  have at320 := concatenate_prefix (body := newBody) (offset := 285) (count := 35) at285 rotateKey
  have tail := rotateQuery.concat rotateKey
  exact ⟨t, at320, ⟨⟨keep tail (by decide +kernel) projected.query,
    keep tail (by decide +kernel) projected.key, keep tail (by decide +kernel) projected.keyNorm,
    keep tail (by decide +kernel) projected.keyHeads, keep tail (by decide +kernel) projected.output⟩,
    preserve_head_zeros rotateKey (by decide +kernel) qZero, kZero⟩⟩

#axiomsClean preserve_head_zeros
#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.RotaryStem


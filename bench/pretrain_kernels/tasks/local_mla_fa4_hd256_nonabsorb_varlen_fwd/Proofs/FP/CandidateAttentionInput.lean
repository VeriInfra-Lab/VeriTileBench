import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.RotaryStem
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateKeyMatrixRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateValueMatrixRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateWideScore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateAttentionInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open CandidateConcat (FirstHeads)
open CandidateHeadPack (Packed)
open QueryHeadWords (HeadZeros)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 13000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev body := Kernels.candidate.surfaceBody

private theorem keep {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName}
    {n : Nat} {word : Nat → Cell Word} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs a r n word) :
    MemoryAs b r n word :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)

private theorem retain_head_zeros {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {stride lanes : Nat} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : HeadZeros a r stride lanes) :
    HeadZeros b r stride lanes := by
  intro head lane
  obtain ⟨sign, word⟩ := data head lane
  exact ⟨sign, (preserved M r _ code frame a b walk.ran).trans word⟩

private theorem retain_zero {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : ZeroMemory a r n) : ZeroMemory b r n := by
  intro i inside
  obtain ⟨sign, word⟩ := data i inside
  exact ⟨sign, (preserved M r i code frame a b walk.ran).trans word⟩

private theorem retain_heads {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {side : Bool} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : FirstHeads a r side) : FirstHeads b r side where
  first g := (preserved M r _ code frame a b walk.ran).trans (data.first g)
  later g i active := by
    obtain ⟨sign, word⟩ := data.later g i active
    exact ⟨sign, (preserved M r _ code frame a b walk.ran).trans word⟩

private theorem retain_packed {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {side : Bool} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : Packed a r side) : Packed b r side where
  first g := (preserved M r _ code frame a b walk.ran).trans (data.first g)
  later g i active := by
    obtain ⟨sign, word⟩ := data.later g i active
    exact ⟨sign, (preserved M r _ code frame a b walk.ran).trans word⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend (GeometryBackend.geometricInput rest)) limits (body.take 352) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_2" (g.val * 2304) = fp scoreWord) ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun _ => bf plus16) := by
  let M := primitive (GeometryBackend.geometricInput rest)
  obtain ⟨a, prior, detail⟩ := RotaryStem.candidate rest s input
  let data := detail.projected
  obtain ⟨b, projectKey, _, keyWords⟩ := CandidateMatrix.executeWordsCandidate49 M limits a
    data.keyNorm data.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, projectValue, _, valueWords⟩ := CandidateMatrix.executeWordsCandidate50 M limits b
    (keep projectKey (by decide +kernel) data.keyNorm) (keep projectKey (by decide +kernel) data.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cores := projectKey.concat projectValue
  have q : MemoryAs c "candidate_vmm_1" 2048 QueryProjection.values :=
    keep cores (by decide +kernel) (fun i inside => data.query i (by omega))
  have k : MemoryAs c "candidate_vbmm" 1536
      (fun i => bf (VeriTile.Triton.FP.NonAbsorbWideScore.headLane Bool.false (decide (i % 192 = 0)))) :=
    keep projectValue (by decide +kernel) (fun i inside => keyWords i (by omega))
  obtain ⟨d, joined, qHeads, kHeads⟩ := CandidateConcat.execute M c q k
    (retain_head_zeros cores (by decide +kernel) detail.queryRotated)
    (retain_zero cores (by decide +kernel) detail.keyRotated)
  obtain ⟨e, qPack, query⟩ := CandidateHeadPack.Query.execute M d qHeads
  obtain ⟨f, kPack, key⟩ := CandidateHeadPack.Key.execute M e
    (retain_heads qPack (by decide +kernel) kHeads)
  obtain ⟨t, dot, scores, _⟩ := CandidateWideScore.execute M f
    (retain_packed kPack (by decide +kernel) query) key
  have at324 := concatenate_prefix (body := body) (offset := 320) (count := 4) prior projectKey
  have at328 := concatenate_prefix (body := body) (offset := 324) (count := 4) at324 projectValue
  have at338 := concatenate_prefix (body := body) (offset := 328) (count := 10) at328 joined
  have at343 := concatenate_prefix (body := body) (offset := 338) (count := 5) at338 qPack
  have at348 := concatenate_prefix (body := body) (offset := 343) (count := 5) at343 kPack
  have at352 := concatenate_prefix (body := body) (offset := 348) (count := 4) at348 dot
  have scored := joined.concat (qPack.concat (kPack.concat dot))
  exact ⟨t, at352, scores, keep scored (by decide +kernel) valueWords,
    keep (cores.concat scored) (by decide +kernel) data.output⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateAttentionInput


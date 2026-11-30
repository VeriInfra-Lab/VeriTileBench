import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.KeyReorder

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.RotaryPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open ReferenceSource (slice limits)
open ProjectionSource (body machine)
open CandidatePrefix (next keep)
open AngleWords (firstAngle cosine sine cosine_finite sine_finite)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000

private theorem keep_angles {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {code : List ComputeStmt}
    (run : Trace M b code s t) (unchanged : code.all (avoids "candidate_vmul_18") = Bool.true)
    (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    OriginLanes t "candidate_vmul_18" firstAngle :=
  fun i => (preserved M "candidate_vmul_18" i.val _ unchanged s t run.ran).trans (angles i)

private theorem keep_query_rotation {M : Algebra Word} {b : RegionName → Nat}
    {s t : State Word} {code : List ComputeStmt} (run : Trace M b code s t)
    (unchanged : code.all (avoids "candidate_vadd_6") = Bool.true)
    (data : ZeroMemory s "candidate_vadd_6" 512) : ZeroMemory t "candidate_vadd_6" 512 := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  exact ⟨sign, (preserved M "candidate_vadd_6" i _ unchanged s t run.ran).trans word⟩

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word) (input : CandidatePrefix.Result s) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 228 135) s t ∧
      ZeroMemory t "candidate_vadd_6" 512 ∧
      KeyReorder.Latent t KeyReorder.output ∧ KeyReorder.Rotary t KeyReorder.output := by
  obtain ⟨a, runA, angles⟩ := AngleWords.prepare rest reuse s input.rotaryPosition
  obtain ⟨b, runB, qcos⟩ := AngleWords.queryCos rest reuse a angles
  obtain ⟨c, runC, qsin⟩ := AngleWords.querySin rest reuse b
    (keep_angles runB (by cases reuse <;> decide +kernel) angles)
  have beforeQ := next 228 45 10 (next 228 35 10 runA runB) runC
  obtain ⟨d, runD, queryRotation⟩ := RotaryTransport.QueryRotation.execute rest reuse c
    (fun i inside => keep beforeQ (by cases reuse <;> decide +kernel) input.projection.query i (by omega))
    cosine sine (keep runC (by cases reuse <;> decide +kernel) qcos) qsin cosine_finite sine_finite
  have anglesD := keep_angles (next 263 20 25 (next 263 10 10 runB runC) runD)
    (by cases reuse <;> decide +kernel) angles
  obtain ⟨e, runE, kcos⟩ := AngleWords.keyCos rest reuse d anglesD
  obtain ⟨f, runF, ksin⟩ := AngleWords.keySin rest reuse e
    (keep_angles runE (by cases reuse <;> decide +kernel) anglesD)
  have beforeK := next 228 80 20 (next 228 55 25 beforeQ runD) (next 308 10 10 runE runF)
  obtain ⟨g, runG, keyRotation⟩ := RotaryTransport.KeyRotation.execute rest reuse f
    (fun i inside => keep beforeK (by cases reuse <;> decide +kernel) input.projection.latent i (by omega))
    cosine sine (keep runF (by cases reuse <;> decide +kernel) kcos) ksin cosine_finite sine_finite
  have throughRotation := next 228 100 25 beforeK runG
  have indices : SortPublish.sortedIndices g := fun i =>
    (preserved (machine rest) SortPublish.indices i.val _ (by cases reuse <;> decide +kernel) s g
      throughRotation.ran).trans (input.sortedIndices i)
  obtain ⟨t, tail, latent, rotary⟩ := KeyReorder.execute rest reuse g indices
    (keep throughRotation (by cases reuse <;> decide +kernel) input.projection.normalized) keyRotation
  exact ⟨t, next 228 125 10 throughRotation tail,
    keep_query_rotation (next 308 45 10 (next 308 20 25 (next 308 10 10 runE runF) runG) tail)
      (by cases reuse <;> decide +kernel) queryRotation,
    latent, rotary⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.RotaryPrefix

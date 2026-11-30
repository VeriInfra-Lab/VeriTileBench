import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.KeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RotaryTransport

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.RotaryPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish (sortedIndices indices)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (firstAngle cosine sine cosine_finite sine_finite)
open ProjectionSource (body machine)
open ReferenceSource (limits)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private abbrev earlier := local_mla_fa4_te_rope_cp_absorb_fwd.BufferBounds.bounds
private abbrev old := local_mla_fa4_te_rope_cp_absorb_fwd.Kernels.candidate.surfaceBody

private def ports228 : List RegionName := ["candidate_vdiv_2", "candidate_vmul_17", "candidate_vpow_5", "candidate_vreciprocal_2"]

private theorem capacity228 (r : RegionName) (member : r ∈ ports228) : earlier r = limits r := by
  have all : ports228.all (fun p => decide (earlier p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem bounds228 (M : Algebra Word) :
    Transfers M earlier limits (slice old 228 20) := by
  have capacityAt := capacity228
  prove_bound_transfer capacityAt
private def ports248 : List RegionName := ["candidate_vadd_5", "candidate_vmul_17", "candidate_vmul_18", "candidate_vsub_8", "candidate_vto_copy_24"]

private theorem capacity248 (r : RegionName) (member : r ∈ ports248) : earlier r = limits r := by
  have all : ports248.all (fun p => decide (earlier p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem bounds248 (M : Algebra Word) :
    Transfers M earlier limits (slice old 248 15) := by
  have capacityAt := capacity248
  prove_bound_transfer capacityAt
private def ports263 : List RegionName := ["candidate_vcos_2", "candidate_vmul_18", "candidate_vsin_2", "candidate_vto_copy_25", "candidate_vto_copy_26"]

private theorem capacity263 (r : RegionName) (member : r ∈ ports263) : earlier r = limits r := by
  have all : ports263.all (fun p => decide (earlier p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem bounds263 (M : Algebra Word) :
    Transfers M earlier limits (slice old 263 20) := by
  have capacityAt := capacity263
  prove_bound_transfer capacityAt
private def ports283 : List RegionName := ["candidate_vadd_6", "candidate_vmm_1", "candidate_vmul_19", "candidate_vmul_20", "candidate_vneg", "candidate_vstack", "candidate_vto_copy_25", "candidate_vto_copy_26"]

private theorem capacity283 (r : RegionName) (member : r ∈ ports283) : earlier r = limits r := by
  have all : ports283.all (fun p => decide (earlier p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem bounds283 (M : Algebra Word) :
    Transfers M earlier limits (slice old 283 25) := by
  have capacityAt := capacity283
  prove_bound_transfer capacityAt
private def ports308 : List RegionName := ["candidate_vcos_3", "candidate_vmul_18", "candidate_vsin_3", "candidate_vto_copy_27", "candidate_vto_copy_28"]

private theorem capacity308 (r : RegionName) (member : r ∈ ports308) : earlier r = limits r := by
  have all : ports308.all (fun p => decide (earlier p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem bounds308 (M : Algebra Word) :
    Transfers M earlier limits (slice old 308 20) := by
  have capacityAt := capacity308
  prove_bound_transfer capacityAt

private theorem bound_angle (M : Algebra Word) : Transfers M earlier limits (slice old 228 35) :=
  (show slice old 228 20 ++ slice old 248 15 = slice old 228 35 from rfl) ▸
    append (bounds228 M) (bounds248 M)

private theorem move {M : Algebra Word} {oldCode code : List ComputeStmt} {s t : State Word}
    (agree : oldCode = code) (capacity : Transfers M earlier limits oldCode)
    (ran : Trace M earlier oldCode s t) : Trace M limits code s t :=
  pin ⟨ran.ran, trace _ _ _ _ capacity _ ran.safe⟩ agree

theorem execute (rest : Algebra Word) (s : State Word) (input : CandidatePrefix.Result s) :
    ∃ t, Trace (machine rest) limits (slice body 228 125) s t ∧
      ZeroMemory t "candidate_vadd_6" 512 ∧ ZeroMemory t "candidate_vadd_7" 64 ∧
      sortedIndices t ∧
      MemoryAs t "candidate_vto_copy_23" 32768 (fun _ => bf one16) ∧
      CandidateProjection.KeyWeights t ∧ CandidateProjection.OutputWeights t ∧
      MemoryAs t "candidate_vmm_1" 196608
        (fun i => bf (VeriTile.Triton.FP.NonAbsorbWideScore.headLane Bool.true (decide (i % 192 = 0)))) := by
  let M := machine rest
  obtain ⟨a, aa, angles⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.prepare rest Bool.false s input.rotaryPosition
  have ra : Trace M limits (slice body 228 35) s a := move rfl (bound_angle M) aa
  obtain ⟨b, ab, qcos⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.queryCos rest Bool.false a angles
  have anglesB : OriginLanes b "candidate_vmul_18" firstAngle := fun i =>
    (preserved M "candidate_vmul_18" i.val _ (by decide +kernel) a b ab.ran).trans (angles i)
  obtain ⟨c, ac, qsin⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.querySin rest Bool.false b anglesB
  have bothQ := next 263 10 10 ab ac
  have rq : Trace M limits (slice body 263 20) a c := move rfl (bounds263 M) bothQ
  have throughTrig := next 228 35 20 ra rq
  obtain ⟨d, ad, query⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RotaryTransport.QueryRotation.execute rest Bool.false c
    (fun i hi => keep throughTrig (by decide +kernel) input.projection.query i (by omega))
    cosine sine (keep ac (by decide +kernel) qcos) qsin cosine_finite sine_finite
  have rd : Trace M limits (slice body 283 25) c d := move rfl (bounds283 M) ad
  have throughQ := next 228 55 25 throughTrig rd
  have anglesD : OriginLanes d "candidate_vmul_18" firstAngle := fun i =>
    (preserved M "candidate_vmul_18" i.val _ (by decide +kernel) a d
      (next 263 20 25 rq rd).ran).trans (angles i)
  obtain ⟨e, ae, kcos⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.keyCos rest Bool.false d anglesD
  have anglesE : OriginLanes e "candidate_vmul_18" firstAngle := fun i =>
    (preserved M "candidate_vmul_18" i.val _ (by decide +kernel) d e ae.ran).trans (anglesD i)
  obtain ⟨f, af, ksin⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.keySin rest Bool.false e anglesE
  have rk : Trace M limits (slice body 308 20) d f := move rfl (bounds308 M) (next 308 10 10 ae af)
  have throughKeyTrig := next 228 80 20 throughQ rk
  obtain ⟨t, rt, key⟩ := KeyRotation.execute rest f
    (fun i hi => keep throughKeyTrig (by decide +kernel) input.projection.keyLatent i (by omega))
    cosine sine (keep af (by decide +kernel) kcos) ksin cosine_finite sine_finite
  have whole := next 228 100 25 throughKeyTrig rt
  refine ⟨t, whole, ?_, key, ?_, keep whole (by decide +kernel) input.projection.normalized,
    keep whole (by decide +kernel) input.projection.keyHeads,
    keep whole (by decide +kernel) input.projection.outputWeight,
    keep whole (by decide +kernel) input.projection.query⟩
  · intro i hi
    obtain ⟨sign, word⟩ := query i hi
    exact ⟨sign, (preserved M "candidate_vadd_6" i _ (by decide +kernel) d t
      (next 308 20 25 rk rt).ran).trans word⟩
  · intro i
    exact (preserved M indices i.val _ (by decide +kernel) s t whole.ran).trans
      (input.sortedIndices i)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.RotaryPrefix

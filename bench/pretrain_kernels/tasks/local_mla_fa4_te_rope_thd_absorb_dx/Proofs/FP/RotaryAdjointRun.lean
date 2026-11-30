import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryCoefficients
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjoint.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjoint.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjoint.Pack

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjointRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep finite_keep)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 24000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem stitch {M : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (beginning : Trace M limits (chunk offset first) s a)
    (ending : Trace M limits (chunk (offset + first) last) a t) :
    Trace M limits (chunk offset (first + last)) s t := by
  apply pin (beginning.concat ending)
  simp only [chunk, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] Kernels.candidate in
private theorem key (rest : Algebra Word) (s : State Word)
    (input : ZeroMemory s "candidate_vsum_4" 8192) (coefficients : RotaryCoefficients.FiniteCoefficients s) :
    ∃ t, Trace (machine rest) limits (chunk 951 35) s t ∧
      ZeroMemory t "candidate_vadd_21" 8192 := by
  obtain ⟨s956, step951, word956⟩ := RotaryAdjoint.Stage951.execute rest s
    input coefficients.keySin
  have through956 := step951
  obtain ⟨s961, step956, word961⟩ := RotaryAdjoint.Stage956.execute rest s956
    (zero_keep step951 (by decide +kernel) input) (finite_keep step951 (by decide +kernel) coefficients.keyCos)
  have through961 := stitch 951 5 5 through956 step956
  obtain ⟨s966, step961, word966⟩ := RotaryAdjoint.Stage961.execute rest s961
    (zero_keep step956 (by decide +kernel) word956)
  have through966 := stitch 951 10 5 through961 step961
  obtain ⟨s971, step966, word971⟩ := RotaryAdjoint.Stage966.execute rest s966
    (zero_keep (step956.concat step961) (by decide +kernel) word956)
  have through971 := stitch 951 15 5 through966 step966
  obtain ⟨s976, step971, word976⟩ := RotaryAdjoint.Stage971.execute rest s971
    word971
  have through976 := stitch 951 20 5 through971 step971
  obtain ⟨s981, step976, word981⟩ := RotaryAdjoint.Stage976.execute rest s976
    (zero_keep (step966.concat step971) (by decide +kernel) word966) word976
  have through981 := stitch 951 25 5 through976 step976
  obtain ⟨s986, step981, word986⟩ := RotaryAdjoint.Stage981.execute rest s981
    (zero_keep (step961.concat (step966.concat (step971.concat step976))) (by decide +kernel) word961) word981
  have through986 := stitch 951 30 5 through981 step981
  exact ⟨s986, through986, word986⟩

attribute [local irreducible] Kernels.candidate in
private theorem query (rest : Algebra Word) (s : State Word)
    (input : ZeroMemory s "candidate_vcat_12" 196608) (coefficients : RotaryCoefficients.FiniteCoefficients s) :
    ∃ t, Trace (machine rest) limits (chunk 986 35) s t ∧
      ZeroMemory t "candidate_vadd_23" 65536 := by
  obtain ⟨s991, step986, word991⟩ := RotaryAdjoint.Stage986.execute rest s
    input coefficients.querySin
  have through991 := step986
  obtain ⟨s996, step991, word996⟩ := RotaryAdjoint.Stage991.execute rest s991
    (zero_keep step986 (by decide +kernel) input) (finite_keep step986 (by decide +kernel) coefficients.queryCos)
  have through996 := stitch 986 5 5 through991 step991
  obtain ⟨s1001, step996, word1001⟩ := RotaryAdjoint.Stage996.execute rest s996
    (zero_keep step991 (by decide +kernel) word991)
  have through1001 := stitch 986 10 5 through996 step996
  obtain ⟨s1006, step1001, word1006⟩ := RotaryAdjoint.Stage1001.execute rest s1001
    (zero_keep (step991.concat step996) (by decide +kernel) word991)
  have through1006 := stitch 986 15 5 through1001 step1001
  obtain ⟨s1011, step1006, word1011⟩ := RotaryAdjoint.Stage1006.execute rest s1006
    word1006
  have through1011 := stitch 986 20 5 through1006 step1006
  obtain ⟨s1016, step1011, word1016⟩ := RotaryAdjoint.Stage1011.execute rest s1011
    (zero_keep (step1001.concat step1006) (by decide +kernel) word1001) word1011
  have through1016 := stitch 986 25 5 through1011 step1011
  obtain ⟨s1021, step1016, word1021⟩ := RotaryAdjoint.Stage1016.execute rest s1016
    (zero_keep (step996.concat (step1001.concat (step1006.concat step1011))) (by decide +kernel) word996) word1016
  have through1021 := stitch 986 30 5 through1016 step1016
  exact ⟨s1021, through1021, word1021⟩

open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

theorem keep_coefficients {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M b code s t) (coefficients : RotaryCoefficients.FiniteCoefficients s)
    (qc : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_24") = Bool.true)
    (qs : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_25") = Bool.true)
    (kc : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_26") = Bool.true)
    (ks : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_27") = Bool.true) :
    RotaryCoefficients.FiniteCoefficients t :=
  ⟨finite_keep ran qc coefficients.queryCos, finite_keep ran qs coefficients.querySin,
    finite_keep ran kc coefficients.keyCos, finite_keep ran ks coefficients.keySin⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (keyWords : MemoryAs s "candidate_vsum_4" 8192 (fun _ => bf plus16))
    (queryWords : MemoryAs s "candidate_vcat_12" 196608 (fun _ => bf plus16))
    (coefficients : RotaryCoefficients.FiniteCoefficients s) :
    ∃ t, Trace (machine rest) limits (chunk 951 75) s t ∧
      ZeroMemory t "candidate_vadd_21" 8192 ∧ ZeroMemory t "candidate_vcat_16" 196608 := by
  have keyZero : ZeroMemory s "candidate_vsum_4" 8192 := fun i hi => ⟨Bool.false, keyWords i hi⟩
  have queryZero : ZeroMemory s "candidate_vcat_12" 196608 := fun i hi => ⟨Bool.false, queryWords i hi⟩
  obtain ⟨a, keyRun, rotatedKey⟩ := key rest s keyZero coefficients
  have kept := keep_coefficients keyRun coefficients (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨b, queryRun, rotatedQuery⟩ := query rest a (zero_keep keyRun (by decide +kernel) queryZero) kept
  have through := stitch 951 35 35 keyRun queryRun
  obtain ⟨t, pack, packed⟩ := RotaryAdjoint.Stage1021.execute rest b
    (zero_keep through (by decide +kernel) queryZero) rotatedQuery
  exact ⟨t, stitch 951 70 5 through pack, zero_keep (queryRun.concat pack) (by decide +kernel) rotatedKey, packed⟩

#axiomsClean keep_coefficients
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjointRun

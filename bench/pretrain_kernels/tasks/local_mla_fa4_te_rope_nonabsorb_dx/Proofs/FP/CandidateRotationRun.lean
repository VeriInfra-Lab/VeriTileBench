import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryCoefficients
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryAdjoint.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryAdjoint.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryAdjoint.Pack

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRotationRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep finite_keep)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open RotaryMachine (machine)
open local_mla_fa4_te_rope_thd_absorb_dx

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 24000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem stitch {M : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (beginning : Trace M limits (chunk offset first) s a)
    (ending : Trace M limits (chunk (offset + first) last) a t) :
    Trace M limits (chunk offset (first + last)) s t := by
  apply pin (beginning.concat ending)
  simp only [chunk, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
private theorem key (rest : Algebra Word) (s : State Word)
    (input : ZeroMemory s "candidate_vsum_1" 16384) (coefficients : RotaryCoefficients.FiniteCoefficients s) :
    ∃ t, Trace (machine rest) limits (chunk 602 35) s t ∧
      ZeroMemory t "candidate_vadd_13" 16384 := by
  obtain ⟨s607, step602, word607⟩ := RotaryAdjoint.Stage602.execute rest s
    input coefficients.keySin
  have through607 := step602
  obtain ⟨s612, step607, word612⟩ := RotaryAdjoint.Stage607.execute rest s607
    (zero_keep step602 (by decide +kernel) input) (finite_keep step602 (by decide +kernel) coefficients.keyCos)
  have through612 := stitch 602 5 5 through607 step607
  obtain ⟨s617, step612, word617⟩ := RotaryAdjoint.Stage612.execute rest s612
    (zero_keep step607 (by decide +kernel) word607)
  have through617 := stitch 602 10 5 through612 step612
  obtain ⟨s622, step617, word622⟩ := RotaryAdjoint.Stage617.execute rest s617
    (zero_keep (step607.concat step612) (by decide +kernel) word607)
  have through622 := stitch 602 15 5 through617 step617
  obtain ⟨s627, step622, word627⟩ := RotaryAdjoint.Stage622.execute rest s622
    word622
  have through627 := stitch 602 20 5 through622 step622
  obtain ⟨s632, step627, word632⟩ := RotaryAdjoint.Stage627.execute rest s627
    (zero_keep (step617.concat step622) (by decide +kernel) word617) word627
  have through632 := stitch 602 25 5 through627 step627
  obtain ⟨s637, step632, word637⟩ := RotaryAdjoint.Stage632.execute rest s632
    (zero_keep (step612.concat (step617.concat (step622.concat step627))) (by decide +kernel) word612) word632
  have through637 := stitch 602 30 5 through632 step632
  exact ⟨s637, through637, word637⟩

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
private theorem query (rest : Algebra Word) (s : State Word)
    (input : ZeroMemory s "candidate_vadd_10" 393216) (coefficients : RotaryCoefficients.FiniteCoefficients s) :
    ∃ t, Trace (machine rest) limits (chunk 637 35) s t ∧
      ZeroMemory t "candidate_vadd_15" 131072 := by
  obtain ⟨s642, step637, word642⟩ := RotaryAdjoint.Stage637.execute rest s
    input coefficients.querySin
  have through642 := step637
  obtain ⟨s647, step642, word647⟩ := RotaryAdjoint.Stage642.execute rest s642
    (zero_keep step637 (by decide +kernel) input) (finite_keep step637 (by decide +kernel) coefficients.queryCos)
  have through647 := stitch 637 5 5 through642 step642
  obtain ⟨s652, step647, word652⟩ := RotaryAdjoint.Stage647.execute rest s647
    (zero_keep step642 (by decide +kernel) word642)
  have through652 := stitch 637 10 5 through647 step647
  obtain ⟨s657, step652, word657⟩ := RotaryAdjoint.Stage652.execute rest s652
    (zero_keep (step642.concat step647) (by decide +kernel) word642)
  have through657 := stitch 637 15 5 through652 step652
  obtain ⟨s662, step657, word662⟩ := RotaryAdjoint.Stage657.execute rest s657
    word657
  have through662 := stitch 637 20 5 through657 step657
  obtain ⟨s667, step662, word667⟩ := RotaryAdjoint.Stage662.execute rest s662
    (zero_keep (step652.concat step657) (by decide +kernel) word652) word662
  have through667 := stitch 637 25 5 through662 step662
  obtain ⟨s672, step667, word672⟩ := RotaryAdjoint.Stage667.execute rest s667
    (zero_keep (step647.concat (step652.concat (step657.concat step662))) (by decide +kernel) word647) word667
  have through672 := stitch 637 30 5 through667 step667
  exact ⟨s672, through672, word672⟩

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

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (keyWords : MemoryAs s "candidate_vsum_1" 16384 (fun _ => bf plus16))
    (queryWords : MemoryAs s "candidate_vadd_10" 393216 (fun _ => bf plus16))
    (coefficients : RotaryCoefficients.FiniteCoefficients s) :
    ∃ t, Trace (machine rest) limits (chunk 602 75) s t ∧
      ZeroMemory t "candidate_vadd_13" 16384 ∧ ZeroMemory t "candidate_vcat_5" 393216 := by
  have keyZero : ZeroMemory s "candidate_vsum_1" 16384 := fun i hi => ⟨Bool.false, keyWords i hi⟩
  have queryZero : ZeroMemory s "candidate_vadd_10" 393216 := fun i hi => ⟨Bool.false, queryWords i hi⟩
  obtain ⟨a, keyRun, rotatedKey⟩ := key rest s keyZero coefficients
  have kept := keep_coefficients keyRun coefficients (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨b, queryRun, rotatedQuery⟩ := query rest a (zero_keep keyRun (by decide +kernel) queryZero) kept
  have through := stitch 602 35 35 keyRun queryRun
  obtain ⟨t, pack, packed⟩ := RotaryAdjoint.Stage672.execute rest b
    (zero_keep through (by decide +kernel) queryZero) rotatedQuery
  exact ⟨t, stitch 602 70 5 through pack, zero_keep (queryRun.concat pack) (by decide +kernel) rotatedKey, packed⟩

#axiomsClean keep_coefficients
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRotationRun

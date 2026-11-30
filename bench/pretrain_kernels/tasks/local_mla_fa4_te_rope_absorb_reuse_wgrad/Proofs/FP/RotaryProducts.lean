import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PreparedRotations
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.RotaryReads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.RotaryCastsSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.RotaryCastsSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.FirstRotarySource.Multiply
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.SecondRotarySource.Multiply
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.RotaryProducts
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
open PreparedRotations (machine)
open SignedRotaryProduct (Wide)
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000
def start : Sequence → Nat | .first => 305 | .second => 399
def port : Sequence → RegionName | .first => "candidate_vbmm_3" | .second => "candidate_vbmm_4"
private def q : Sequence → RegionName | .first => "candidate_vto_copy_28" | .second => "candidate_vto_copy_33"
private def k : Sequence → RegionName | .first => "candidate_vto_copy_29" | .second => "candidate_vto_copy_34"
abbrev Result (seq : Sequence) (s : State Word) := MemoryAs s (port seq) 131072 (fun _ => fp zero32)
private abbrev f := RotaryCastsSource.names
private abbrev bounds := local_mla_fa4_te_rope_absorb_reuse_wgrad.WitnessInput.bounds
private abbrev part (i n : Nat) := (RotaryCastsSource.targetBody.drop i).take n

private theorem sourceZero {s : State Word} {a b : RegionName} {n : Nat}
    (same : f.regions a = b) (data : ZeroMemory s b n) : ZeroMemory (relabel f.symm s) a n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  refine ⟨sign, ?_⟩
  change s.mem (f.regions a) i = _
  rw [same, word]

private theorem keepWide {s t : State Word} {M : Algebra Word} {b : RegionName → Nat} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} (ran : Trace M b code s t) (safe : code.all (avoids r) = Bool.true) (data : Wide s r n) : Wide t r n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  exact ⟨sign, (preserved M r i code safe s t ran.ran).trans word⟩

private theorem casts (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (query : ZeroMemory s "candidate_vadd_4" 131072) (key : ZeroMemory s "candidate_vadd_5" 16384) :
    ∃ t, Trace (model rest) bounds (part (start seq) 10) s (relabel f t) ∧ Wide t (q seq) 65536 ∧ Wide t (k seq) 8192 := by
  let M := machine rest
  let x := relabel f.symm s
  have qz := sourceZero (a := "candidate_vadd_4") (by decide +kernel) query
  have kz := sourceZero (a := "candidate_vadd_5") (by decide +kernel) key
  cases seq
  · let a := (CandidateRotationCode.QueryPack.evaluate M 65536 x).val
    let t := (CandidateRotationCode.KeyPack.evaluate M 8192 a).val
    have left := CandidateRotationCode.QueryPack.trace M 65536 x RotaryCastsSource.former (by decide) (by decide +kernel) (by decide +kernel)
    have right := CandidateRotationCode.KeyPack.trace M 8192 a RotaryCastsSource.former (by decide) (by decide +kernel) (by decide +kernel)
    have qword := RotaryReads.firstQuery M x qz
    have kword := RotaryReads.firstKey M a (zero_keep left (by decide +kernel) kz)
    have ran : Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) RotaryCastsSource.former
        (RotaryCastsSource.slice RotaryCastsSource.donorBody 305 10) x t := pin (left.concat right) (by rfl)
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at ran
    exact ⟨t, RotaryCastsSource.First.transport _ s t ran, keepWide right (by decide +kernel) qword, kword⟩
  · let a := (CandidateSecondWiden.Query.evaluate M 65536 x).val
    let t := (CandidateSecondWiden.Key.evaluate M 8192 a).val
    have left := CandidateSecondWiden.Query.trace M 65536 x RotaryCastsSource.former (by decide) (by decide +kernel) (by decide +kernel)
    have right := CandidateSecondWiden.Key.trace M 8192 a RotaryCastsSource.former (by decide) (by decide +kernel) (by decide +kernel)
    have qword := RotaryReads.secondQuery M x qz
    have kword := RotaryReads.secondKey M a (zero_keep left (by decide +kernel) kz)
    have ran : Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) RotaryCastsSource.former
        (RotaryCastsSource.slice RotaryCastsSource.donorBody 388 10) x t := pin (left.concat right) (by rfl)
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at ran
    exact ⟨t, RotaryCastsSource.Second.transport _ s t ran, keepWide right (by decide +kernel) qword, kword⟩

private theorem pullWide {rename : Renaming} {s : State Word} {a b : RegionName} {n : Nat}
    (same : rename.regions b = f.regions a) (data : Wide s a n) :
    Wide (relabel rename.symm (relabel f s)) b n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  refine ⟨sign, ?_⟩
  change (relabel f s).mem (rename.regions b) i = _
  rw [same, relabel_mem, word]

theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (query : ZeroMemory s "candidate_vadd_4" 131072) (key : ZeroMemory s "candidate_vadd_5" 16384) :
    ∃ t, Trace (model rest) bounds (part (start seq) 14) s t ∧ Result seq t := by
  obtain ⟨a, front, queryWide, keyWide⟩ := casts rest seq s query key
  let M := machine rest
  cases seq
  · open FirstRotarySource in
      obtain ⟨b, dot, _, result⟩ := SignedRotaryProduct.execute M former (relabel names.symm (relabel f a))
        (pullWide (by decide +kernel) queryWide) (pullWide (by decide +kernel) keyWide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at dot
      rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at dot
      have actual := Multiply.transport _ (relabel f a) b dot
      exact ⟨_, pin (front.concat actual) (by rfl), target_memory (names := names) (by decide +kernel) result⟩
  · open SecondRotarySource in
      obtain ⟨b, dot, _, result⟩ := SignedRotaryProduct.execute M former (relabel names.symm (relabel f a))
        (pullWide (by decide +kernel) queryWide) (pullWide (by decide +kernel) keyWide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at dot
      rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at dot
      have actual := Multiply.transport _ (relabel f a) b dot
      exact ⟨_, pin (front.concat actual) (by rfl), target_memory (names := names) (by decide +kernel) result⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.RotaryProducts

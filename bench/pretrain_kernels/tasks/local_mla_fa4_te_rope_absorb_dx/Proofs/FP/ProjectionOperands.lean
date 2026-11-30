import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateProjectionsSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.ProjectionOperands
open local_mla_fa4_absorb_dx

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_absorb_sink_dsink.CandidateKeyValue
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx.CandidateProjectionsSource (body limits slice)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 5500000

abbrev InputGradient (s : State Word) := MemoryAs s "input1" 131072 (fun _ => bf plus16)
abbrev Gradient (s : State Word) := MemoryAs s "candidate_vmm_8" 262144 (fun _ => bf plus16)
abbrev KeyWords (s : State Word) := MemoryAs s "candidate_vbmm_4" 262144 (fun i => Key.outputWord (i % 1024))
abbrev ValueWords (s : State Word) := MemoryAs s "candidate_vbmm_5" 262144 (fun i => Value.outputWord (i % 1024))

private abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)

private abbrev PackedKey (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16))

theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (data i live)

attribute [local irreducible] relabel in
private theorem project_gradient (M : Algebra Word) (s : State Word)
    (gradient : InputGradient s)
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits (slice body 256 8) s t ∧ Gradient t := by
  let registerMap := CandidateProjectionsSource.Upstream.names
  obtain ⟨t, ran, found⟩ := local_mla_fa4_absorb_sink_dsink.CandidateGradientProjection.execute M
    (relabel registerMap.symm s)
    (source_memory (names := registerMap) (source := "input1") (target := "input1") (by decide +kernel) gradient)
    (source_memory (names := registerMap) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6")
      (by decide +kernel) weight)
  exact ⟨relabel registerMap t, CandidateProjectionsSource.Upstream.transfer (model M) s t ran,
    target_memory (names := registerMap) (source := "candidate_vmm_8") (target := "candidate_vmm_8")
      (by decide +kernel) found⟩

attribute [local irreducible] relabel in
private theorem project_key (M : Algebra Word) (s : State Word) (coefficients : Coefficients s) (weight : PackedKey s) :
    ∃ t, Trace (model M) limits (slice body 264 4) s t ∧ KeyWords t := by
  let registerMap := CandidateProjectionsSource.Key.names
  obtain ⟨t, ran, found⟩ := Key.execute M (relabel registerMap.symm s)
    (source_memory (names := registerMap) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_19")
      (by decide +kernel) coefficients)
    (source_memory (names := registerMap) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5")
      (by decide +kernel) weight)
  exact ⟨relabel registerMap t, CandidateProjectionsSource.Key.transfer (model M) s t ran,
    target_memory (names := registerMap) (source := "candidate_vbmm_4") (target := "candidate_vbmm_4")
      (by decide +kernel) found⟩

attribute [local irreducible] relabel in
private theorem project_value (M : Algebra Word) (s : State Word) (coefficients : Coefficients s) (weight : PackedKey s) :
    ∃ t, Trace (model M) limits (slice body 268 4) s t ∧ ValueWords t := by
  let registerMap := CandidateProjectionsSource.Value.names
  obtain ⟨t, ran, found⟩ := Value.execute M (relabel registerMap.symm s)
    (source_memory (names := registerMap) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_19")
      (by decide +kernel) coefficients)
    (source_memory (names := registerMap) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5")
      (by decide +kernel) weight)
  exact ⟨relabel registerMap t, CandidateProjectionsSource.Value.transfer (model M) s t ran,
    target_memory (names := registerMap) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5")
      (by decide +kernel) found⟩

private theorem partition : slice body 256 8 ++ (slice body 264 4 ++ slice body 268 4) = slice body 256 16 := rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word) (normalized : Coefficients s) (keyWeight : PackedKey s)
    (outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16))
    (upstream : InputGradient s) :
    ∃ t, Trace (model M) limits (slice body 256 16) s t ∧ Gradient t ∧ KeyWords t ∧ ValueWords t := by
  obtain ⟨a, gradientRun, gradientWords⟩ := project_gradient M s upstream outputWeight
  obtain ⟨b, keyRun, keyWords⟩ := project_key M a (keep gradientRun (by decide +kernel) normalized)
    (keep gradientRun (by decide +kernel) keyWeight)
  obtain ⟨t, valuesRun, valueWords⟩ := project_value M b
    (keep keyRun (by decide +kernel) (keep gradientRun (by decide +kernel) normalized))
    (keep keyRun (by decide +kernel) (keep gradientRun (by decide +kernel) keyWeight))
  exact ⟨t, pin (gradientRun.concat (keyRun.concat valuesRun)) partition,
    keep (keyRun.concat valuesRun) (by decide +kernel) gradientWords,
    keep valuesRun (by decide +kernel) keyWords, valueWords⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.ProjectionOperands

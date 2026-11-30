import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateNormalizationReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointMatrix.HeadKeys
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryCoefficients
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateRotationSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidatePreparationSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidatePreparationSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidatePreparationSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateSetupSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateSetup

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane initialLatent sixteen32 inverse16 one16 sixteen16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 23000000

open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

structure Saved (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 128 (fun _ => fp inverse16)
  keyInput : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => fp sixteen32)
  keyNorm : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))

def savedRegions : List RegionName :=
  ["candidate_vto_copy_20", "candidate_vrsqrt", "candidate_vto_copy_22", "candidate_vrsqrt_1",
    "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy", "candidate_vto_copy_2", "candidate_vto_copy_3"]

theorem keep_saved {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {program : List ComputeStmt}
    (ran : Trace M b program s t) (data : Saved s)
    (frame : savedRegions.all (fun r => program.all (avoids r)) = Bool.true) : Saved t := by
  have cell {r : RegionName} {n : Nat} {v : Nat → Cell Word} (member : r ∈ savedRegions)
      (before : MemoryAs s r n v) : MemoryAs t r n v :=
    keep ran (List.all_eq_true.mp frame r member) before
  exact ⟨cell (by decide) data.queryInput, cell (by decide) data.queryNorm,
    cell (by decide) data.keyInput, cell (by decide) data.keyNorm, cell (by decide) data.queryGain,
    cell (by decide) data.keyGain, cell (by decide) data.queryWeight, cell (by decide) data.queryHeads,
    cell (by decide) data.keyWeight⟩


structure Ready (s : State Word) : Prop where
  query : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s "candidate_vcat_8" Bool.true
  key : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s "candidate_vcat_9" Bool.false
  values : MemoryAs s "candidate_vbmm_8" 131072 (fun _ => bf plus16)
  upstream : MemoryAs s "candidate_vmm_10" 131072 (fun _ => bf plus16)
  keyHeads : local_mla_fa4_absorb_varlen_dx.AdjointMatrix.HeadKeys.Coefficients s
  saved : Saved s
  rotary : RotaryCoefficients.FiniteCoefficients s

private theorem prepLayout :
    CandidatePreparationSource.slice CandidatePreparationSource.donor 80 57 ++
    CandidatePreparationSource.slice CandidatePreparationSource.donor 137 49 =
      local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionCorrespondence.candidate Bool.false := rfl

private theorem layout :
    body.take 186 ++ (chunk 186 125 ++ chunk 311 26) = body.take 337 := rfl

private theorem projectionLayout :
    body.take 80 ++ (chunk 80 57 ++ chunk 137 49) = body.take 186 := rfl

private theorem inputs_at {s : State Word} (n : Renaming)
    (wq : n.regions "parameter0" = "parameter0") (gq : n.regions "parameter1" = "parameter1")
    (projQ : n.regions "parameter2" = "parameter2") (wk : n.regions "parameter3" = "parameter3")
    (gk : n.regions "parameter4" = "parameter4") (projK : n.regions "parameter5" = "parameter5")
    (wo : n.regions "parameter6" = "parameter6") (tokens : n.regions "input0" = "input0")
    (i : Inputs s) : Inputs (relabel n.symm s) :=
  ⟨source_memory wq i.wq, source_memory gq i.gq, source_memory projQ i.projQ,
    source_memory wk i.wk, source_memory gk i.gk, source_memory projK i.projK,
    source_memory wo i.wo, source_memory tokens i.tokens⟩

private theorem move_score {s : State Word} {n : Renaming} {old new : RegionName} {q : Bool}
    (named : n.regions old = new) (data : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s old q) :
    local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords (relabel n s) new q := by
  intro i hi
  obtain ⟨w, mem, lane⟩ := data i hi
  refine ⟨w, ?_, lane⟩
  rw [← named]
  exact (relabel_mem n s old i).trans mem

theorem rename_finite {s : State Word} {n : Renaming} {old new : RegionName}
    (named : n.regions old = new) (data : FiniteMemory s old 8192) :
    FiniteMemory (relabel n s) new 8192 := by
  intro i hi
  obtain ⟨w, mem, sign, size, finite⟩ := data i hi
  refine ⟨w, ?_, sign, size, finite⟩
  rw [← named]
  exact (relabel_mem n s old i).trans mem

abbrev Projected := local_mla_fa4_te_rope_thd_absorb_fwd.ProjectedRun.Result "candidate_"

attribute [local irreducible] Kernels.candidate relabel in
theorem project (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps (body.take 186) s t ∧ Projected t ∧ Saved t := by
  let M := backend rest
  let n := CandidatePreparationSource.names
  obtain ⟨p, pre, ready⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionRun.candidate Bool.false (withSincos rest)
    (relabel n.symm s) (inputs_at n rfl rfl rfl rfl rfl rfl rfl rfl input)
  obtain ⟨a, pr, projected⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ProjectedRun.candidate (primitive rest) Bool.false p divisor ready
  have readback := local_mla_fa4_absorb_varlen_dx.CandidateNormalizationReadback.execute (primitive rest) p a divisor ready pr projected.latent
  obtain ⟨mid, pa, pb⟩ := split (pin pr prepLayout.symm)
  have first := CandidatePreparationSource.Part1.execute M s p pre
  have second := CandidatePreparationSource.Part2.execute M (relabel n p) mid ((relabel_inverse n.symm p).symm ▸ pa)
  have third := CandidatePreparationSource.Part3.execute M (relabel n mid) a ((relabel_inverse n.symm mid).symm ▸ pb)
  let a' := relabel n a
  have saved : Saved a' := ⟨target_memory (names := n) rfl readback.queryInput,
    target_memory (names := n) rfl readback.queryNorm, target_memory (names := n) rfl readback.keyInput,
    target_memory (names := n) rfl readback.keyNorm,
    target_memory (names := n) rfl (keep pr (by decide +kernel) ready.queryGain),
    target_memory (names := n) rfl (keep pr (by decide +kernel) ready.keyGain),
    target_memory (names := n) rfl (keep pr (by decide +kernel) ready.queryWeight),
    target_memory (names := n) rfl (keep pr (by decide +kernel) ready.queryHeads),
    target_memory (names := n) rfl (keep pr (by decide +kernel) ready.keyWeight)⟩
  exact ⟨a', pin (first.concat (second.concat third)) projectionLayout,
    ⟨target_memory (names := n) rfl projected.query, target_memory (names := n) rfl projected.latent,
      target_memory (names := n) rfl projected.normalized, target_memory (names := n) rfl projected.keyHeads,
      target_memory (names := n) rfl projected.outputWeight⟩, saved⟩

theorem keep_projected {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M b code s t) (data : Projected s)
    (q : code.all (avoids "candidate_vmm_1") = Bool.true)
    (k : code.all (avoids "candidate_vmm_2") = Bool.true)
    (n : code.all (avoids "candidate_vto_copy_23") = Bool.true)
    (h : code.all (avoids "candidate_vto_copy_5") = Bool.true)
    (o : code.all (avoids "candidate_vto_copy_6") = Bool.true) :
    Projected t :=
  ⟨keep ran q data.query, keep ran k data.latent, keep ran n data.normalized,
    keep ran h data.keyHeads, keep ran o data.outputWeight⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem finish_setup (rest : Algebra Word) (s : State Word) (projected : Projected s)
    (saved : Saved s) (coefficients : RotaryCoefficients.FiniteCoefficients s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (backend rest) caps (chunk 311 26) s t ∧ Ready t := by
  let M := backend rest
  let finish := CandidateSetupSource.names
  have mapped : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result (relabel finish.symm s) := ⟨
    source_memory (names := finish) rfl projected.query, source_memory (names := finish) rfl projected.latent,
    source_memory (names := finish) rfl projected.normalized, source_memory (names := finish) rfl projected.keyHeads,
    source_memory (names := finish) rfl projected.outputWeight⟩
  obtain ⟨t, ended, packed⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSetup.finish rest
    (relabel finish.symm s) mapped (source_memory (names := finish) rfl gradient)
    (zero_move (p := finish.symm) rfl q) (zero_move (p := finish.symm) rfl k)
  have final := CandidateSetupSource.Slice.execute M s t ended
  exact ⟨relabel finish t, final,
    ⟨move_score (n := finish) rfl packed.query, move_score (n := finish) rfl packed.key,
      target_memory (names := finish) rfl packed.value, target_memory (names := finish) rfl packed.upstream,
      keep final (by decide +kernel) projected.keyHeads,
      keep_saved final saved (by decide +kernel),
      ⟨finite_keep final (by decide +kernel) coefficients.queryCos,
        finite_keep final (by decide +kernel) coefficients.querySin,
        finite_keep final (by decide +kernel) coefficients.keyCos,
        finite_keep final (by decide +kernel) coefficients.keySin⟩⟩⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps (body.take 337) s t ∧ Ready t := by
  let M := backend rest
  let rot := CandidateRotationSource.names
  obtain ⟨a, before, projected, saved⟩ := project rest s input divisor
  obtain ⟨b, rr, query, key, coeff⟩ := RotaryCoefficients.execute rest Bool.false (relabel rot.symm a)
    (source_memory (names := rot) rfl projected.query) (source_memory (names := rot) rfl projected.latent)
  have rotation := CandidateRotationSource.execute M a b rr
  obtain ⟨t, final, ready⟩ := finish_setup rest (relabel rot b)
    (keep_projected rotation projected (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (keep_saved rotation saved (by decide +kernel))
    ⟨rename_finite (n := rot) rfl coeff.queryCos, rename_finite (n := rot) rfl coeff.querySin,
      rename_finite (n := rot) rfl coeff.keyCos, rename_finite (n := rot) rfl coeff.keySin⟩
    (keep (before.concat rotation) (by decide +kernel) gradient)
    (zero_move (p := rot) rfl query) (zero_move (p := rot) rfl key)
  exact ⟨t, pin (before.concat (rotation.concat final)) layout, ready⟩

#axiomsClean project
#axiomsClean finish_setup

#axiomsClean execute
end

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateSetup

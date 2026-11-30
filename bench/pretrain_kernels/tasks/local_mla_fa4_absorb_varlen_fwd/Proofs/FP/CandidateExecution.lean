import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateQueryPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateFirstSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateLaterSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateOutputSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Absorb
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.KeyPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.RotaryScore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Latent
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.FirstAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Segment2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Segment3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Output

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (primitive backend)
open TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateSource (slice donorBody targetBody former limits names join transfer)
open CandidateRotationWords (ZeroMemory)
open QueryHeadWords (HeadZeros)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 23000000

private abbrev absorbed (s : State Word) := MemoryAs s "candidate_vbmm" 524288 CandidateAbsorbedQuery.outputWord

private theorem keep_zeros {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} (ran : Trace M limits code s t)
    (check : code.all (avoids r) = Bool.true) (words : ZeroMemory s r n) : ZeroMemory t r n := by
  intro i hi
  obtain ⟨sign, word⟩ := words i hi
  exact ⟨sign, (preserved M r i code check s t ran.ran).trans word⟩

private theorem keep_heads {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {stride lanes : Nat} (ran : Trace M limits code s t)
    (check : code.all (avoids r) = Bool.true) (words : HeadZeros s r stride lanes) :
    HeadZeros t r stride lanes := by
  intro head lane
  obtain ⟨sign, word⟩ := words head lane
  exact ⟨sign, (preserved M r (head.val * stride + lane.val) code check s t ran.ran).trans word⟩

private theorem donor_first :
    slice donorBody 320 5 ++ (slice donorBody 325 4 ++ (slice donorBody 329 18 ++ slice donorBody 347 51)) =
      slice donorBody 320 78 := rfl

private theorem target_first :
    slice targetBody 329 5 ++ (slice targetBody 334 4 ++ (slice targetBody 338 18 ++ slice targetBody 356 51)) =
      slice targetBody 329 78 := rfl

attribute [local irreducible] Kernels.candidate relabel in
private theorem first_attention (rest : Algebra Word) (s : State Word)
    (query : CandidateQueryPack.QueryOrigin s)
    (key : ZeroMemory s "candidate_vcat_5" 64) (value : absorbed s)
    (normal : MemoryAs s "candidate_vto_copy_21" 65536
      (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 329 78) s t ∧
      FirstCandidateValues.FirstValueRows (relabel names.symm t) := by
  let M := backend rest
  have q : CandidateRotaryPack.QueryOrigin (relabel names.symm s) := by
    intro h i
    obtain ⟨sign, word⟩ := query h i
    exact ⟨sign, (relabel_mem names.symm s "candidate_vto_copy_22" _).trans word⟩
  have k : ZeroMemory (relabel names.symm s) "candidate_vadd_6" 64 := by
    intro i hi
    obtain ⟨sign, word⟩ := key i hi
    exact ⟨sign, (relabel_mem names.symm s "candidate_vcat_5" i).trans word⟩
  obtain ⟨t, run, cells⟩ := CandidateFirstSuffix.execute rest (relabel names.symm s) q k
    (source_memory (names := names) rfl value) (source_memory (names := names) rfl normal)
  have program : ProgramCorrespondence names (slice donorBody 320 78) (slice targetBody 329 78) := by
    rw [← donor_first, ← target_first]
    exact join CandidateSource.KeyPack.correspondence
      (join CandidateSource.RotaryScore.correspondence
        (join CandidateSource.Latent.correspondence CandidateSource.FirstAttention.correspondence))
  have caps : Transfers M former (sourceBounds names limits) (slice donorBody 320 78) := by
    rw [← donor_first]
    exact append (CandidateSource.KeyPack.bounded M)
      (append (CandidateSource.RotaryScore.bounded M)
        (append (CandidateSource.Latent.bounded M) (CandidateSource.FirstAttention.bounded M)))
  exact ⟨relabel names t, transfer M _ _ s t program caps run, (relabel_inverse names.symm t).symm ▸ cells⟩

private theorem keep_values {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t)
    (check : code.all (avoids (names.regions "candidate_vmm_4")) = Bool.true)
    (values : FirstCandidateValues.FirstValueRows (relabel names.symm s)) :
    FirstCandidateValues.FirstValueRows (relabel names.symm t) := by
  intro head lane
  exact (preserved M (names.regions "candidate_vmm_4") (head.val * 24576 + lane.val) code check
    s t ran.ran).trans (values head lane)

private theorem donor_end : slice donorBody 564 21 = donorBody.drop 564 := rfl
private theorem target_end : slice targetBody 573 21 = targetBody.drop 573 := rfl

attribute [local irreducible] Kernels.candidate relabel CandidateQueryPack.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  let m := primitive rest
  obtain ⟨b, at320, inputs, qZero, kZero⟩ := CandidatePreparation.execute rest s divisor input
  obtain ⟨d, donorAbsorb, qAbsorbed, _⟩ := CandidateAbsorbedQuery.execute m Bool.false former (relabel names.symm b)
    (source_memory (names := names) rfl inputs.query)
    (source_memory (names := names) rfl inputs.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let c := relabel names d
  have absorb := CandidateSource.Absorb.transport M b d donorAbsorb
  let e := (CandidateQueryPack.evaluate m .first 24576 c).val
  have pack1 : Trace M limits (slice targetBody 324 5) c e :=
    pin (CandidateQueryPack.trace m .first 24576 c limits (by decide +kernel) (by decide +kernel))
      (CandidateQueryPack.source .first)
  have packed := CandidateQueryPack.first_words m c (keep_heads absorb (by decide +kernel) qZero)
  have afterRotation := absorb.concat pack1
  obtain ⟨f, first, firstValues⟩ := first_attention rest e packed (keep_zeros afterRotation (by decide +kernel) kZero)
    (keep pack1 (by decide +kernel) (target_memory (names := names) rfl qAbsorbed))
    (keep afterRotation (by decide +kernel) inputs.normalized)
  let g := (CandidateQueryPack.evaluate m .second 8192 f).val
  have pack2 : Trace M limits (slice targetBody 407 5) f g :=
    pin (CandidateQueryPack.trace m .second 8192 f limits (by decide +kernel) (by decide +kernel))
      (CandidateQueryPack.source .second)
  obtain ⟨u, numeric2⟩ := CandidateLaterSuffix.segment2 m Bool.false (relabel names.symm g)
  let h := relabel names u
  have second := CandidateSource.Segment2.transport M g u numeric2
  let i := (CandidateQueryPack.evaluate m .third 32768 h).val
  have pack3 : Trace M limits (slice targetBody 490 5) h i :=
    pin (CandidateQueryPack.trace m .third 32768 h limits (by decide +kernel) (by decide +kernel))
      (CandidateQueryPack.source .third)
  obtain ⟨v, numeric3⟩ := CandidateLaterSuffix.segment3 m Bool.false (relabel names.symm i)
  let j := relabel names v
  have third := CandidateSource.Segment3.transport M i v numeric3
  have later := pack2.concat (second.concat (pack3.concat third))
  have afterStem := afterRotation.concat (first.concat later)
  obtain ⟨w, numericOut, result⟩ := CandidateOutputSuffix.execute rest (relabel names.symm j)
    (keep_values later (by decide +kernel) firstValues)
    (source_memory (names := names) rfl (keep afterStem (by decide +kernel) inputs.keyHeads))
    (source_memory (names := names) rfl (keep afterStem (by decide +kernel) inputs.outputWeight))
  have tail := pin (CandidateSource.Output.transport M j w (pin numericOut donor_end.symm)) target_end
  have at324 := concatenate_prefix (body := targetBody) (offset := 320) (count := 4) at320 absorb
  have at329 := concatenate_prefix (body := targetBody) (offset := 324) (count := 5) at324 pack1
  have at407 := concatenate_prefix (body := targetBody) (offset := 329) (count := 78) at329 first
  have at412 := concatenate_prefix (body := targetBody) (offset := 407) (count := 5) at407 pack2
  have at490 := concatenate_prefix (body := targetBody) (offset := 412) (count := 78) at412 second
  have at495 := concatenate_prefix (body := targetBody) (offset := 490) (count := 5) at490 pack3
  have at573 := concatenate_prefix (body := targetBody) (offset := 495) (count := 78) at495 third
  exact ⟨relabel names w, concatenate_tail (body := targetBody) (offset := 573) at573 tail,
    (relabel_mem names w "out" 0).trans result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateExecution

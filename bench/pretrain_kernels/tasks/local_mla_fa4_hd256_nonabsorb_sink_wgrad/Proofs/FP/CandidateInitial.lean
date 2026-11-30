import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.InitialCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ProjectionCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateInitial

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen16 one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidatePreparationSource (donorBody targetBody names limits former slice)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000

private abbrev oldLimits := local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix.bounds

private theorem keep {M : Algebra Word} {b : RegionName → Nat}
    {code : List ComputeStmt} {s t : State Word} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M b code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

private theorem recover {M : Algebra Word} {b : RegionName → Nat}
    {code : List ComputeStmt} {s t : State Word} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M b code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs t r n f) : MemoryAs s r n f :=
  fun i hi => ((preserved M r i code frame s t ran.ran).symm).trans (data i hi)

private theorem layouts :
    (donorBody.take 50 ++ slice donorBody 50 20) ++ slice donorBody 70 20 =
      donorBody.take 90 := rfl

private theorem exact_projection :
    candidate0.surfaceBody ++ (candidate1.surfaceBody ++ (candidate2.surfaceBody ++
      (candidate3.surfaceBody ++ (candidate4.surfaceBody ++ (candidate5.surfaceBody ++
        (candidate6.surfaceBody ++ (candidate7.surfaceBody ++ (candidate8.surfaceBody ++ candidate9.surfaceBody)))))))) =
      donorBody.take 50 := rfl

private theorem fit_projection :
    ∀ r n, (r, n) ∈ candidateProjectionPorts → n ≤ oldLimits r :=
  covered (by decide +kernel)

private theorem undo (ren : Renaming) (s : State Word) : relabel ren.symm (relabel ren s) = s := by
  have twice : ren.symm.symm = ren := by cases ren; simp only [Renaming.symm, Equiv.symm_symm]
  have cancel := relabel_inverse ren.symm s
  rwa [twice] at cancel

structure Ready (s : State Word) : Prop where
  values : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryNorm : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyNorm : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)
  preKey : ProjectionCasts.ScaledKey s "candidate_vmul_5"
  preOutput : MemoryAs s "candidate_vmul_6" 1048576 (fun _ => fp zero32)

private theorem input_at_seed (s : State Word) (input : Input s) : Input (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "input0") (by decide +kernel) input.tokens,
    source_memory (names := names) (source := "parameter0") (by decide +kernel) input.queryProjection,
    source_memory (names := names) (source := "parameter1") (by decide +kernel) input.queryBias,
    source_memory (names := names) (source := "parameter2") (by decide +kernel) input.queryHeads,
    source_memory (names := names) (source := "parameter3") (by decide +kernel) input.keyProjection,
    source_memory (names := names) (source := "parameter4") (by decide +kernel) input.keyBias,
    source_memory (names := names) (source := "parameter5") (by decide +kernel) input.keyHeads,
    source_memory (names := names) (source := "parameter6") (by decide +kernel) input.outputWeights,
    source_memory (names := names) (source := "parameter7") (by decide +kernel) input.sinkLogits⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (model rest) limits (targetBody.take 70) s t ∧ Ready (relabel names.symm t) := by
  let seed := relabel names.symm s
  have data := input_at_seed s input
  obtain ⟨finished, complete, prepared⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix.candidate_prepares rest seed data
  have combined : Trace (model rest) former
      ((donorBody.take 50 ++ slice donorBody 50 20) ++ slice donorBody 70 20) seed finished :=
    Eq.mpr (congrArg (fun code => Trace (model rest) former code seed finished) layouts) complete
  obtain ⟨at70, first70, remaining⟩ := ReferenceInitial.split combined
  obtain ⟨at50, first50, next20⟩ := ReferenceInitial.split first70
  obtain ⟨projected, projection, _, _, _, _, key, output, _, _⟩ :=
    candidate_projection_prefix (literalRest rest) oldLimits fit_projection seed
      data.tokens data.queryProjection data.queryBias data.queryHeads data.keyProjection
      data.keyBias data.keyHeads data.outputWeights
  have projectedRun : Trace (model rest) oldLimits (donorBody.take 50) seed projected :=
    pin projection exact_projection
  have same : projected = at50 := Option.some.inj (projectedRun.ran.symm.trans first50.ran)
  have ready : Ready at70 :=
    ⟨recover remaining (by decide +kernel) prepared.tokens,
      recover remaining (by decide +kernel) prepared.queryWeights,
      recover remaining (by decide +kernel) prepared.queryNorm,
      recover remaining (by decide +kernel) prepared.queryHeads,
      recover remaining (by decide +kernel) prepared.keyWeights,
      recover remaining (by decide +kernel) prepared.keyNorm,
      keep next20 (by decide +kernel) (same ▸ key),
      keep next20 (by decide +kernel) (same ▸ output)⟩
  have prefixLayout : donorBody.take 50 ++ slice donorBody 50 20 = donorBody.take 70 := rfl
  have executed := CandidatePreparationSource.InitialCasts.transport (model rest) s at70 (pin first70 prefixLayout)
  exact ⟨relabel names at70, executed, Eq.mp (congrArg Ready (undo names at70).symm) ready⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateInitial

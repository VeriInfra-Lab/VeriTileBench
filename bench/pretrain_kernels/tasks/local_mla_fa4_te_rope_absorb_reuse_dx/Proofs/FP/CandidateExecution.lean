import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.GradientSuffix
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.CandidateExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)
open local_mla_fa4_te_rope_nonabsorb_dx.CandidateRotationRun (keep_coefficients)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model)
open PackedAdjointSource (limits targetBody slice)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 22000000
private abbrev p := PackedAdjointSource.names
private theorem frame {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName}
    (ran : Trace M limits code (relabel p a) (relabel p b)) (safe : code.all (avoids (p.regions r)) = Bool.true)
    (i : Nat) : b.mem r i = a.mem r i :=
  (relabel_mem p b r i).symm.trans ((preserved M _ i code safe _ _ ran.ran).trans (relabel_mem p a r i))

private theorem retain {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code (relabel p a) (relabel p b)) (safe : code.all (avoids (p.regions r)) = Bool.true)
    (field : MemoryAs a r n f) : MemoryAs b r n f :=
  fun i hi => (frame ran safe i).trans (field i hi)

private theorem retainHead {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName} {side : Bool}
    (ran : Trace M limits code (relabel p a) (relabel p b)) (safe : code.all (avoids (p.regions r)) = Bool.true)
    (field : Head16 a r 393216 side) : Head16 b r 393216 side := by
  intro i hi
  rw [frame ran safe i]
  exact field i hi


private theorem readBack {s : State Word} {r u : RegionName} {n : Nat} {f : Nat → Cell Word}
    (same : p.regions r = u) (cells : MemoryAs (relabel p s) u n f) : MemoryAs s r n f :=
  fun i hi => (relabel_mem p s r i).symm.trans (same.symm ▸ cells i hi)

private theorem finiteBack {s : State Word} {r u : RegionName}
    (same : p.regions r = u) (cells : FiniteMemory (relabel p s) u 8192) : FiniteMemory s r 8192 := by
  intro i hi
  obtain ⟨v, word, bits⟩ := cells i hi
  exact ⟨v, (relabel_mem p s r i).symm.trans (same.symm ▸ word), bits⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (model rest) limits targetBody (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf plus16 := by
  let s := job.initial WitnessInput.sample
  have inputs : Inputs s := by constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)
  have upstream : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient s := by
    intro i hi
    rw [Invocation.initial_mem]
    exact WitnessInput.gradient i hi
  obtain ⟨u, pre, early, saved, angles⟩ := SavedPrefix.execute rest s inputs
  obtain ⟨a, forward, ready⟩ := PackedForward.execute rest u early (keep pre (by decide +kernel) upstream)
  have fields : AdjointPhase.Inputs a := ⟨ready.packed.query, ready.packed.key, ready.packed.values,
    ready.packed.gradient, ready.heads, ready.logs⟩
  obtain ⟨b, first, one⟩ := AdjointPhase.execute rest .first a fields
  have again : AdjointPhase.Inputs b :=
    ⟨retainHead first (by decide +kernel) fields.query, retainHead first (by decide +kernel) fields.key,
     retain first (by decide +kernel) fields.values, retain first (by decide +kernel) fields.gradient,
     keep first (by decide +kernel) fields.heads, retain first (by decide +kernel) fields.logs⟩
  obtain ⟨c, second, two⟩ := AdjointPhase.execute rest .second b again
  have middle := forward.concat (first.concat second)
  have retained : local_mla_fa4_te_rope_absorb_dx.SavedInputWords.Saved c :=
    ⟨readBack (by decide +kernel) (keep middle (by decide +kernel) saved.queryInput),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.queryNorm),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.keyInput),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.keyNorm),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.queryGain),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.keyGain),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.queryWeight),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.queryHeads),
      readBack (by decide +kernel) (keep middle (by decide +kernel) saved.keyWeight)⟩
  have ac := keep_coefficients middle angles (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have table : FiniteCoefficients c :=
    ⟨finiteBack (by decide +kernel) ac.queryCos,
     finiteBack (by decide +kernel) ac.querySin,
     finiteBack (by decide +kernel) ac.keyCos,
     finiteBack (by decide +kernel) ac.keySin⟩
  have left : local_mla_fa4_te_rope_absorb_dx.BackwardHeads.Half .first c := ⟨retain second (by decide +kernel) one.query,
    retain second (by decide +kernel) one.key, retain second (by decide +kernel) one.value⟩
  obtain ⟨t, tail, word⟩ := GradientSuffix.execute rest c left two
    (retain (first.concat second) (by decide +kernel) ready.packed.projected.keyHeads) retained table
  exact ⟨t, pin (pre.concat (middle.concat tail)) (by rfl), word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.CandidateExecution

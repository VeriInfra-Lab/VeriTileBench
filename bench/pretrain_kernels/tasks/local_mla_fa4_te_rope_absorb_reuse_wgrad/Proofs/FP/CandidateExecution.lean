import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WeightPhase
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WeightOutputSource.Write
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightWriteWords
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.CandidateExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
open WeightOutputSource (limits targetBody slice)
noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 17000000
private abbrev p := PackedAdjointSource.names
private abbrev o := WeightOutputSource.names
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

private theorem pull {s : State Word} {r u : RegionName} {n : Nat} {f : Nat → Cell Word}
    (same : o.regions u = p.regions r) (field : MemoryAs s r n f) :
    MemoryAs (relabel o.symm (relabel p s)) u n f :=
  source_memory (names := o) same (target_memory (names := p) rfl field)

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (model rest) limits targetBody (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf plus16 := by
  let s := job.initial WitnessInput.sample
  have inputs : Inputs s := by constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)
  have upstream : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient s := by
    intro i hi
    rw [Invocation.initial_mem]
    exact WitnessInput.gradient i hi
  obtain ⟨a, forward, ready⟩ := PackedForward.execute rest s inputs upstream
  have fields : WeightPhase.Inputs a := ⟨ready.packed.query, ready.packed.key, ready.packed.values,
    ready.packed.gradient, ready.heads, ready.logs⟩
  obtain ⟨b, first, key1, val1⟩ := WeightPhase.execute rest .first a fields
  have again : WeightPhase.Inputs b :=
    ⟨retainHead first (by decide +kernel) fields.query, retainHead first (by decide +kernel) fields.key,
     retain first (by decide +kernel) fields.values, retain first (by decide +kernel) fields.gradient,
     keep first (by decide +kernel) fields.heads, retain first (by decide +kernel) fields.logs⟩
  obtain ⟨c, second, key2, val2⟩ := WeightPhase.execute rest .second b again
  obtain ⟨t, stored, word⟩ := local_mla_fa4_te_rope_absorb_wgrad.WeightWriteWords.execute (scoreOperand rest) (relabel o.symm (relabel p c))
    ⟨pull (by decide +kernel) (retain second (by decide +kernel) key1),
     pull (by decide +kernel) (retain second (by decide +kernel) val1)⟩
    ⟨pull (by decide +kernel) key2, pull (by decide +kernel) val2⟩
    (pull (by decide +kernel) (retain (first.concat second) (by decide +kernel) ready.packed.projected.normalized))
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at stored
  have last := WeightOutputSource.Write.transport _ (relabel p c) t stored
  exact ⟨_, pin (forward.concat (first.concat (second.concat last))) (by rfl), (relabel_mem o t "out" 0).trans word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.CandidateExecution

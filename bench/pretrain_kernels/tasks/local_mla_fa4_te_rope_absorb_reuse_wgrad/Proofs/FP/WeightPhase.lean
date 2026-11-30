import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedDerivatives
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.HeadOutputCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.JoinedHeadCastSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.JoinedHeadCastSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.CastFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.CastSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.FirstReductions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.SecondReductions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.FirstProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.SecondProduct
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.WeightPhase
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores (at_wide)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16 Head32 keep32)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
open local_mla_fa4_te_rope_absorb_dx.CandidateReversePhase (KeyPart ValuePart)
open PackedAdjointSource (names limits slice targetBody)
noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 20500000
def start : Sequence → Nat | .first => 533 | .second => 642
private abbrev n := names
private abbrev h := JoinedHeadCastSource.names
private abbrev pos (seq : Sequence) (i count : Nat) := slice targetBody (start seq + i) count
structure Inputs (s : State Word) : Prop where
  query : Head16 s "candidate_vcat_3" 393216 Bool.true
  key : Head16 s "candidate_vcat_4" 393216 Bool.false
  values : local_mla_fa4_te_rope_absorb_dx.CandidatePacked.Values s
  gradient : local_mla_fa4_te_rope_absorb_dx.CandidatePacked.Gradient s
  heads : CandidateAttention.heads (relabel n s)
  logs : local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.LogNormalizers s

private theorem undo (s : State Word) : relabel n.symm (relabel n s) = s := by
  have twice : n.symm.symm = n := by simp only [Renaming.symm, Equiv.symm_symm]
  have cancel := relabel_inverse n.symm s
  rwa [twice] at cancel

private theorem prepare (rest : Algebra Word) (seq : Sequence) (s : State Word) (fields : Inputs s) :
    ∃ t, Trace (model rest) limits (pos seq 0 20) (relabel n s) (relabel n t) ∧ PackedDerivatives.Casts seq t := by
  obtain ⟨t, old, data⟩ := PackedDerivatives.cast rest seq s fields.query fields.key fields.values fields.gradient
  refine ⟨t, ?_, data⟩
  cases seq
  · exact PackedAdjointSource.CastFirst.transport _ (relabel n s) t ((undo s).symm ▸ old)
  · exact PackedAdjointSource.CastSecond.transport _ (relabel n s) t ((undo s).symm ▸ old)

private theorem headCast (rest : Algebra Word) (seq : Sequence) (s : State Word) (heads : CandidateAttention.heads s) :
    ∃ t, Trace (model rest) limits (pos seq 20 5) s t ∧ PackedDerivatives.wide seq .output (relabel n.symm t) := by
  obtain ⟨t, old, words⟩ := HeadOutputCast.execute (scoreOperand rest) seq (relabel h.symm s)
    (source_memory (names := h) (by decide +kernel) heads)
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at old
  have ran : Trace (model rest) limits (pos seq 20 5) s (relabel h t) := by
    cases seq
    · exact JoinedHeadCastSource.First.transport _ s t old
    · exact JoinedHeadCastSource.Second.transport _ s t old
  exact ⟨_, ran, source_memory (names := n) (by cases seq <;> decide +kernel) (target_memory (names := h) rfl words)⟩

private theorem liftWide {s t : State Word} {code : List ComputeStmt} {r : RegionName} {size : Nat} {f : Nat → Cell Word}
    {M : Algebra Word} (ran : Trace M limits code (relabel n s) t)
    (safe : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids (n.regions r)) = Bool.true)
    (value : MemoryAs s r size f) : MemoryAs (relabel n.symm t) r size f :=
  source_memory (names := n) rfl (keep ran safe (target_memory (names := n) rfl value))

private theorem liftHeads {s t : State Word} {code : List ComputeStmt} {r : RegionName} {side : Bool} {M : Algebra Word}
    (ran : Trace M limits code (relabel n s) t)
    (safe : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids (n.regions r)) = Bool.true)
    (value : Head32 s r 196608 side) : Head32 (relabel n.symm t) r 196608 side :=
  at_wide (m := n.symm) (by simp only [Renaming.symm, Equiv.symm_apply_apply]) (keep32 ran safe (at_wide (m := n) rfl value))

theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (fields : Inputs s) :
    ∃ t, Trace (model rest) limits (pos seq 0 109) (relabel n s) (relabel n t) ∧ KeyPart seq t ∧ ValuePart seq t := by
  obtain ⟨a, first, c⟩ := prepare rest seq s fields
  obtain ⟨b, extra, output⟩ := headCast rest seq (relabel n a) (keep first (by cases seq <;> decide +kernel) fields.heads)
  have c' : PackedDerivatives.Casts seq (relabel n.symm b) :=
    ⟨liftHeads extra (by cases seq <;> decide +kernel) c.query, liftHeads extra (by cases seq <;> decide +kernel) c.key,
     liftWide extra (by cases seq <;> decide +kernel) c.value, liftWide extra (by cases seq <;> decide +kernel) c.gradient⟩
  have sums := liftWide (first.concat extra) (by cases seq <;> decide +kernel) fields.logs
  obtain ⟨d, reduce, data⟩ := PackedDerivatives.reduce rest seq _ c' output sums
  obtain ⟨t, adjoints, k, v⟩ := local_mla_fa4_te_rope_absorb_dx.CandidateReversePhase.keyValue rest seq d data
  have last : Trace (model rest) limits (pos seq 25 84) b (relabel n t) := by
    cases seq
    · open PackedAdjointSource in
        exact pin (transfer _ _ _ b t (join FirstReductions.correspondence FirstProduct.correspondence)
          (FP.AbsorbCandidateBounds.append (FirstReductions.bounded _) (FirstProduct.bounded _)) (reduce.concat adjoints)) (by rfl)
    · open PackedAdjointSource in
        exact pin (transfer _ _ _ b t (join SecondReductions.correspondence SecondProduct.correspondence)
          (FP.AbsorbCandidateBounds.append (SecondReductions.bounded _) (SecondProduct.bounded _)) (reduce.concat adjoints)) (by rfl)
  exact ⟨t, pin (first.concat (extra.concat last)) (by cases seq <;> rfl), k, v⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.WeightPhase

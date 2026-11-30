import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientProductRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateBackwardReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.ProbabilityProduct

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProductInputs

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (read_fp)
open GradientProducts
open GradientProductRun (TermsZero leftOffset rightOffset left_bound right_bound)
open CandidateScoreWiden (Segment width dest size)
open CandidateBackwardReplay (WidenedAt)
open CandidateBackwardZeroCasts (OutputZero)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem response (seg : Segment) (s : State Word)
    (upstream : OutputZero seg .upstream s) (value : OutputZero seg .value s) :
    TermsZero seg .response s := by
  intro g row col lane
  let a := leftOffset seg .response g.val row.val lane.val
  let b := rightOffset seg .response g.val col.val lane.val
  obtain ha : a < CandidateBackwardZeroCasts.size seg :=
    (left_bound seg .response g.val row.val lane.val).trans_le (by cases seg <;> decide)
  obtain hb : b < CandidateBackwardZeroCasts.size seg :=
    (right_bound seg .response g.val col.val lane.val).trans_le (by cases seg <;> decide)
  have leftPort : left seg .response = CandidateBackwardZeroCasts.output seg .upstream := by cases seg <;> rfl
  have rightPort : right seg .response = CandidateBackwardZeroCasts.output seg .value := by cases seg <;> rfl
  change local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero
    (FP.mul .ieeeValue ((s.mem (left seg .response) a).read .real).f32
      ((s.mem (right seg .response) b).read .real).f32)
  rw [leftPort, rightPort, upstream a ha, value b hb]
  simp only [read_fp]
  exact ⟨Bool.false, GradientZeroWords.mul⟩

def side (q : Bool) : Product := if q then .key else .query

theorem heads (q : Bool) (seg : Segment) (s : State Word) (head : WidenedAt seg q s)
    (gradient : GradientPoint.ProbabilityProduct.Output seg s) :
    TermsZero seg (side q) s := by
  intro g row col lane
  let a := leftOffset seg (side q) g.val row.val lane.val
  let b := rightOffset seg (side q) g.val col.val lane.val
  have ha : a < 8 * CandidateWideScore.area seg :=
    (left_bound seg (side q) g.val row.val lane.val).trans_le (by cases seg <;> cases q <;> decide)
  have hb : b < size seg :=
    (right_bound seg (side q) g.val col.val lane.val).trans_le (by cases seg <;> cases q <;> decide)
  have leftPort : left seg (side q) = GradientPoint.ProbabilityProduct.target seg := by cases seg <;> cases q <;> rfl
  have rightPort : right seg (side q) =
      (CandidateBackwardScoreSource.names seg).regions (dest seg q) := by cases seg <;> cases q <;> rfl
  obtain ⟨w, observed, channel⟩ := head b hb
  change s.mem ((CandidateBackwardScoreSource.names seg).regions (dest seg q)) b = _ at observed
  change local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero
    (FP.mul .ieeeValue ((s.mem (left seg (side q)) a).read .real).f32
      ((s.mem (right seg (side q)) b).read .real).f32)
  rw [leftPort, rightPort, gradient a ha, observed]
  simp only [read_fp]
  apply GradientZeroWords.right_head q w
  by_cases origin : b % 192 = 0
  · exact .inl (by simpa only [if_pos origin] using channel)
  · exact .inr (by simpa only [if_neg origin] using channel)

theorem values (seg : Segment) (s : State Word) (exp : BackwardExponentExponent.Output seg s)
    (upstream : OutputZero seg .upstream s) :
    TermsZero seg .value s := by
  intro g row col lane
  let a := leftOffset seg .value g.val row.val lane.val
  let b := rightOffset seg .value g.val col.val lane.val
  have ha : a < 8 * CandidateWideScore.area seg :=
    (left_bound seg .value g.val row.val lane.val).trans_le (by cases seg <;> decide)
  have hb : b < CandidateBackwardZeroCasts.size seg :=
    (right_bound seg .value g.val col.val lane.val).trans_le (by cases seg <;> decide)
  have leftPort : left seg .value = BackwardExponentExponent.target seg := by cases seg <;> rfl
  have rightPort : right seg .value = CandidateBackwardZeroCasts.output seg .upstream := by cases seg <;> rfl
  change local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero
    (FP.mul .ieeeValue ((s.mem (left seg .value) a).read .real).f32
      ((s.mem (right seg .value) b).read .real).f32)
  rw [leftPort, rightPort, exp a ha, upstream b hb]
  simp only [read_fp]
  by_cases active : BackwardExponentShift.active seg a
  · simp only [if_pos active]
    exact ⟨Bool.false, GradientZeroWords.probability_times_zero Bool.true⟩
  · simp only [if_neg active]
    exact ⟨Bool.false, GradientZeroWords.probability_times_zero Bool.false⟩

#axiomsClean response
#axiomsClean heads
#axiomsClean values

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProductInputs

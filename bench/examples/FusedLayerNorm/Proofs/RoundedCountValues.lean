import bench.support.FP.Rounded.SingleRows
namespace VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP
open VeriTile Triton FP.Structural RoundedExt
open RoundedExt.Single
noncomputable section
set_option maxHeartbeats 6000000

def count : Nat := 2^64+1
def batchVariance : ℝ := (count:ℝ)*(1-(count:ℝ))*(1-(count:ℝ))
def denomExact : ℝ := Real.sqrt (batchVariance+1)

theorem count_pos : 0<count := by unfold count; positivity
theorem count_wrap : count%2^64=1 := by norm_num [count]

theorem sqrt1 : back.unary (some .fp32) .sqrt (.fin 1)=.fin 1 := by
  simp [back,FP.ScalarReduction.algebra,algebraOf,Rounding.apply,unaryFin,
    nearestExactSingle,exactSingle,arith,nearest,kindFormat,format]
  norm_num
  exact one24

private theorem sqrt_bounds : (2:ℝ)^95 < denomExact ∧ denomExact < 2^97 := by
  have pos : 0≤batchVariance+1 := by norm_num [batchVariance,count]
  have sq := Real.sq_sqrt pos
  have nn := Real.sqrt_nonneg (batchVariance+1)
  change denomExact^2=batchVariance+1 at sq
  change 0≤denomExact at nn
  constructor
  · by_contra h
    have h' : denomExact≤(2:ℝ)^95 := le_of_not_gt h
    have le := pow_le_pow_left₀ nn h' 2
    norm_num [batchVariance,count] at sq le
    linarith
  · by_contra h
    have h' : (2:ℝ)^97≤denomExact := le_of_not_gt h
    have le := pow_le_pow_left₀ (by positivity) h' 2
    norm_num [batchVariance,count] at sq le
    linarith

theorem sqrt_rounded : ∃ d, back.unary (some .fp32) .sqrt (.fin (batchVariance+1)) = .fin d ∧
    (2:ℝ)^94 < d ∧ d < 2^98 := by
  have lo:=sqrt_bounds.1; have hi:=sqrt_bounds.2
  have pos : 0<denomExact := by linarith
  obtain ⟨d,hd⟩:=nearestExactSingle.finite (some (.lib .sqrt)) (some .fp32) .real denomExact
    (by rw [abs_of_pos pos]; norm_num [safeMax,format]; linarith)
  have near:=nearestExactSingle.near (some (.lib .sqrt)) (some .fp32) .real denomExact d hd
  have p : 0 < batchVariance+1 := by norm_num [batchVariance,count]
  refine ⟨d,?_,?_,?_⟩
  · change nearestExactSingle.apply (some (.lib .sqrt)) (some .fp32) .real (unaryFin .sqrt (batchVariance+1)) = .fin d
    simp [unaryFin,not_lt.mpr p.le,Rounding.apply,←show denomExact=Real.sqrt (batchVariance+1) from rfl,hd]
  · rw [abs_of_pos pos,abs_le] at near
    norm_num [slack,libSlack,roundoff,tiny,format] at near ⊢
    linarith [near.1,lo,hi]
  · rw [abs_of_pos pos,abs_le] at near
    norm_num [slack,libSlack,roundoff,tiny,format] at near ⊢
    linarith [near.2,lo,hi]

theorem nonzero_batch_output :
    ∃ w, back.cast none .real .bf16
      (back.binary (some .fp32) .real .mul (.fin (1-(count:ℝ)))
        (back.binary (some .fp32) .real .div (.fin 1)
          (back.unary (some .fp32) .sqrt (.fin (batchVariance+1))))) = .fin w ∧ w≠0 := by
  obtain ⟨d,hd,dl,du⟩:=sqrt_rounded
  have dp : 0<d := by linarith
  rw [hd,back_div _ _ dp.ne',back_mul]
  let q : ℝ := (1-(count:ℝ))*(1/d)
  have absq : |q| = (2:ℝ)^64/d := by
    have z : 1-(count:ℝ)= -(2:ℝ)^64 := by norm_num [count]
    unfold q
    rw [z,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2^64),abs_of_pos (by positivity : 0<(1:ℝ)/d)]
    ring
  have lo : (2:ℝ)^(-34:ℤ) < |q| := by
    rw [absq]; apply (lt_div_iff₀ dp).2; norm_num at du ⊢; linarith
  have hi : |q| < (2:ℝ)^(-30:ℤ) := by
    rw [absq]; apply (div_lt_iff₀ dp).2; norm_num at dl ⊢; linarith
  obtain ⟨w,hw⟩:=nearestExactSingle.finite none none .bf16 q
    (by norm_num [safeMax,format]; norm_num at hi; linarith)
  have near:=nearestExactSingle.near none none .bf16 q w hw
  refine ⟨w,hw,?_⟩
  intro hz
  rw [hz,zero_sub,abs_neg] at near
  norm_num [slack,roundoff,tiny,format] at near lo hi
  linarith

#axiomsClean count_wrap
#axiomsClean sqrt_rounded
#axiomsClean nonzero_batch_output
end
end VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP

import VeriTile.Meta.StatementAudit
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import VeriTile.Triton.Float.ScalarOps

namespace VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
open VeriTile Triton
open scoped BigOperators
noncomputable section

def scale112 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3dc1848f
def stabilized112 : FP.Value .fp32 := FP.Value.ofBits .fp32 0xbdc1848f
def exp112 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f68eb00

theorem scale_bits112 : scale112.toRat? = some (12682383/134217728) := by decide +kernel
theorem argument_bits112 : stabilized112.toRat? = some (-(12682383/134217728)) := by decide +kernel
theorem exponential_bits112 : exp112.toRat? = some (59627/65536) := by decide +kernel

theorem scale_midpoints112 : (25364765/268435456) < (1 : ℝ) / Real.sqrt 112 ∧
    (1 : ℝ) / Real.sqrt 112 < (25364767/268435456) := by
  have positive := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 112)
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 112)
  have lo : ((((25364765/268435456) : ℝ) * Real.sqrt 112)^2) < 1 := by
    rw [mul_pow, square]
    norm_num
  have hi : (1 : ℝ) < (((25364767/268435456) : ℝ) * Real.sqrt 112)^2 := by
    rw [mul_pow, square]
    norm_num
  have lower := (sq_lt_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ (25364765/268435456)) positive.le)
    (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using lo)
  have upper := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ (25364767/268435456)) positive.le)).1 (by simpa using hi)
  exact ⟨(lt_div_iff₀ positive).2 lower, (div_lt_iff₀ positive).2 upper⟩

theorem exp_midpoints112 :
    |Real.exp (-(12682383/134217728)) - ((59627/65536) : ℝ)| < 1/33554432 := by
  have bound := Real.exp_bound (x := (-(12682383/134217728))) (n := 9) (by norm_num) (by decide)
  have approximation : (∑ k ∈ Finset.range 9, ((-(12682383/134217728)) : ℝ)^k / k.factorial) = (61322812750896900886038762805469802652646257250335668793345332533311/67399866667876599486667537717549076684092861056351431202759025623040) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [approximation] at bound
  have residual : |Real.exp (-(12682383/134217728)) - ((61322812750896900886038762805469802652646257250335668793345332533311/67399866667876599486667537717549076684092861056351431202759025623040))| ≤ (1663344520664235417560149722844114142143441085483683985228001/904625697166532776746648320380374280103671755200316906558262375061821325312) := by
    norm_num [Nat.factorial] at bound ⊢
    exact bound
  have enclosure := abs_le.mp residual
  apply abs_lt.mpr
  constructor <;> linarith only [enclosure.1,enclosure.2]

#axiomsClean scale_bits112
#axiomsClean argument_bits112
#axiomsClean exponential_bits112
#axiomsClean scale_midpoints112
#axiomsClean exp_midpoints112

def scale128 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3db504f3
def stabilized128 : FP.Value .fp32 := FP.Value.ofBits .fp32 0xbdb504f3
def exp128 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f6a5801

theorem scale_bits128 : scale128.toRat? = some (11863283/134217728) := by decide +kernel
theorem argument_bits128 : stabilized128.toRat? = some (-(11863283/134217728)) := by decide +kernel
theorem exponential_bits128 : exp128.toRat? = some (15357953/16777216) := by decide +kernel

theorem scale_midpoints128 : (23726565/268435456) < (1 : ℝ) / Real.sqrt 128 ∧
    (1 : ℝ) / Real.sqrt 128 < (23726567/268435456) := by
  have positive := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 128)
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 128)
  have lo : ((((23726565/268435456) : ℝ) * Real.sqrt 128)^2) < 1 := by
    rw [mul_pow, square]
    norm_num
  have hi : (1 : ℝ) < (((23726567/268435456) : ℝ) * Real.sqrt 128)^2 := by
    rw [mul_pow, square]
    norm_num
  have lower := (sq_lt_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ (23726565/268435456)) positive.le)
    (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using lo)
  have upper := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ (23726567/268435456)) positive.le)).1 (by simpa using hi)
  exact ⟨(lt_div_iff₀ positive).2 lower, (div_lt_iff₀ positive).2 upper⟩

theorem exp_midpoints128 :
    |Real.exp (-(11863283/134217728)) - ((15357953/16777216) : ℝ)| < 1/33554432 := by
  have bound := Real.exp_bound (x := (-(11863283/134217728))) (n := 9) (by norm_num) (by decide)
  have approximation : (∑ k ∈ Finset.range 9, ((-(11863283/134217728)) : ℝ)^k / k.factorial) = (3886986353150150196138574059685423608434122907621722100289256012072993/4246191600076225767660054876205591831097850246550140165773818614251520) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [approximation] at bound
  have residual : |Real.exp (-(11863283/134217728)) - ((3886986353150150196138574059685423608434122907621722100289256012072993/4246191600076225767660054876205591831097850246550140165773818614251520))| ≤ (4654189006943240762054471493156131893648734615105658663421541203/4616304932640816759738146378901049951369036966787217174166812899940474223067136) := by
    norm_num [Nat.factorial] at bound ⊢
    exact bound
  have enclosure := abs_le.mp residual
  apply abs_lt.mpr
  constructor <;> linarith only [enclosure.1,enclosure.2]

#axiomsClean scale_bits128
#axiomsClean argument_bits128
#axiomsClean exponential_bits128
#axiomsClean scale_midpoints128
#axiomsClean exp_midpoints128

end
end VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph

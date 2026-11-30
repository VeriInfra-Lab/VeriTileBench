import bench.bug_detection.tasks.attention__sq16.Proofs.FP.SelectedModel
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.RowWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16 zero32 one16 one32 inf32 wordDot fold_fixed)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

abbrev originalMask := VeriTile.Triton.FP.FiniteMaskAttention.originalMask
abbrev candidateMask := VeriTile.Triton.FP.FiniteMaskAttention.candidateMask

def scaleLiteral (mla : Bool) : ℝ :=
  if mla then 0.07216878364870322 else 0.08838834764831845

def scaleWord (mla : Bool) : FP.Value .fp32 :=
  if mla then FP.round .fp32 .ieeeValue (7216878364870322/100000000000000000 : Rat)
  else FP.round .fp32 .ieeeValue (8838834764831845/100000000000000000 : Rat)

def qUniform := FP.Value.ofBits .bf16 0x4300
def kUniform := FP.Value.ofBits .bf16 0xc280

def dotWord (mla : Bool) := FP.Value.ofBits .fp32 (if mla then 0xc9c00000 else 0xc9800000)

def depth (mla : Bool) : Nat := if mla then 192 else 128

theorem uniform_dot (mla : Bool) :
    wordDot (depth mla) (fun _=>qUniform) (fun _=>kUniform)=dotWord mla := by
  cases mla <;> decide +kernel

def scoreWord (mla candidate : Bool) : FP.Value .fp32 :=
  let dot := dotWord mla
  FP.cast .fp32 .ieeeValue
    (if candidate then FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue dot (scaleWord mla))
    else FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue dot) (FP.cast .bf16 .ieeeValue (scaleWord mla)))

def shifted (mla : Bool) : FP.Value .fp32 :=
  FP.sub .ieeeValue (scoreWord mla Bool.true) candidateMask

def scoreAt (mla candidate : Bool) (key : Nat) : FP.Value .fp32 :=
  if key=0 then scoreWord mla candidate else VeriTile.Triton.FP.FiniteMaskAttention.fillValue candidate

def maxValue (mla candidate : Bool) : FP.Value .fp32 :=
  if candidate then candidateMask else scoreWord mla Bool.false

theorem keep_guard_mask (mla : Bool) :
    FP.cast .fp32 .ieeeValue (FP.add .ieeeValue
      (FP.cast .bf16 .ieeeValue (scoreWord mla Bool.false))
      (FP.cast .bf16 .ieeeValue originalMask))=originalMask := by
  cases mla <;> decide +kernel

theorem keep_guard_zero (mla : Bool) :
    FP.cast .fp32 .ieeeValue (FP.add .ieeeValue
      (FP.cast .bf16 .ieeeValue (scoreWord mla Bool.false)) zero16)=scoreWord mla Bool.false := by
  cases mla <;> decide +kernel

theorem shifted_underflow (mla : Bool) :
    ∃ x : Rat, (shifted mla).toRat?=some x ∧ (x : ℝ)≤(-150 : ℝ) := by
  let x := ((shifted mla).toRat?).getD 0
  refine ⟨x,?_,?_⟩
  · cases mla <;> decide +kernel
  · have rational : x ≤ (-150 : Rat) := by cases mla <;> decide +kernel
    have real : (x : ℝ) ≤ ((-150 : Rat) : ℝ) := Rat.cast_le.mpr rational
    simpa using real

theorem selected_exp_exact (mla : Bool) :
    ∃ x : Rat, (shifted mla).toRat?=some x ∧ 0<Real.exp x ∧ Real.exp x<1/(2:ℝ)^150 := by
  obtain ⟨x,bits,small⟩ := shifted_underflow mla
  exact ⟨x,bits,VeriTile.Triton.FP.FiniteMaskAttention.underflow x small⟩

#axiomsClean uniform_dot
#axiomsClean keep_guard_mask
#axiomsClean keep_guard_zero
#axiomsClean selected_exp_exact
end
end VeriTile.Triton.FP.BaddbmmMask

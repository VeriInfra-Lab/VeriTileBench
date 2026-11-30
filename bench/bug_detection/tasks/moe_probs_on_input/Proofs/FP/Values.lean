import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Projection

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (p32 tiny16 big16 two16 half32 half16 read_word
  SampleMemory singleWord x_sparse gate_sparse down_sparse sparse_dot activationWith siluWith)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 6800000
set_option linter.unusedSimpArgs false

def Probability (s : State Carrier) (token slot : Nat) : Prop :=
  s.mem "route_prob" (token*6+slot)=Cell.mk .bf16 (value16 selectedWeight)

theorem weighted_row (rest : Algebra Carrier) (s : State Carrier)
    (sample : SampleMemory s.mem) (token slot : Nat) (p : Probability s token slot) (i : Fin 2048) :
    weightedInput (profile rest) s token slot (0,i,PUnit.unit)=value16 (singleWord selectedWeight i.val) := by
  have mul (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
  have same (a : Carrier) : (profile rest).cast none .bf16 .bf16 a=a := rfl
  have w : weightAt s token slot=value16 selectedWeight := by
    unfold weightAt
    rw [p,read_word]
  simp only [weightedInput,same,w,x_sparse s.mem sample,mul]
  by_cases nonzero : i.val=0
  · simp only [singleWord,if_pos nonzero]
    exact congrArg value16 (by decide +kernel)
  · simp only [singleWord,if_neg nonzero]
    exact congrArg value16 (by decide +kernel)

theorem product_row (rest : Algebra Carrier) (s : State Carrier)
    (sample : SampleMemory s.mem) (token slot : Nat) (p : Probability s token slot)
    (region : RegionName) (given result : FP.Value .bf16)
    (inputs : ∀ o, s.mem region o=Cell.mk .bf16 (value16 (singleWord given o))) (j : Fin 640)
    (first : FP.add .ieeeValue zero32 (FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue selectedWeight) (FP.cast .fp32 .ieeeValue given))=FP.cast .fp32 .ieeeValue result)
    (keep : FP.add .ieeeValue (FP.cast .fp32 .ieeeValue result) zero32=FP.cast .fp32 .ieeeValue result)
    (narrow : FP.cast .bf16 .ieeeValue (FP.cast .fp32 .ieeeValue result)=result) :
    castDot (profile rest) (dot16 (extra rest)) (weightedInput (profile rest) s token slot) (MoETopKRenorm.gateInput s.mem region slot)
      (0,j,PUnit.unit)=value16 (if slot=0 ∧ j.val=0 then result else zero16) := by
  let a := weightedInput (profile rest) s token slot
  let b := MoETopKRenorm.gateInput s.mem region slot
  have prod := ordered_words (extra rest) a b (0 : Fin 1) j
    (fun i=>singleWord selectedWeight i.val) (fun i=>singleWord (if slot=0 ∧ j.val=0 then given else zero16) i.val)
    (weighted_row rest s sample token slot p) (fun i=>gate_sparse s.mem region given inputs slot i j)
  change dot16 (extra rest) a b (0,j,PUnit.unit)=_ at prod
  have lifted := congrArg (fun v : Carrier=>(profile rest).cast none .fp32 .bf16 v) prod
  refine lifted.trans ?_
  by_cases active : slot=0 ∧ j.val=0
  · simp only [if_pos active]
    rw [sparse_dot 2047 _ _ _ first keep]
    exact congrArg value16 narrow
  · simp only [if_neg active]
    rw [sparse_dot 2047 selectedWeight zero16 zero32 (by decide +kernel) zero_add_zero]
    exact congrArg value16 narrow_zero

theorem gate_value (rest : Algebra Carrier) (s : State Carrier) (sample : SampleMemory s.mem)
    (token slot : Nat) (p : Probability s token slot) (j : Fin 640) :
    gateTile (profile rest) (dot16 (extra rest)) s token slot (0,j,PUnit.unit)=
      value16 (if slot=0 ∧ j.val=0 then gateWord else zero16) :=
  product_row rest s sample token slot p "gate" tiny16 gateWord sample.gate j
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem up_value (rest : Algebra Carrier) (s : State Carrier) (sample : SampleMemory s.mem)
    (token slot : Nat) (p : Probability s token slot) (j : Fin 640) :
    upTile (profile rest) (dot16 (extra rest)) s token slot (0,j,PUnit.unit)=
      value16 (if slot=0 ∧ j.val=0 then upWord else zero16) :=
  product_row rest s sample token slot p "up" big16 upWord sample.up j
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem activated_words (rest : Algebra Carrier) (active : Bool) :
    activationWith (profile rest) (value16 (if active then gateWord else zero16))
      (value16 (if active then upWord else zero16))=value16 (if active then activatedWord else zero16) := by
  have cast (x : FP.Value .bf16) :
      (profile rest).cast p32 .bf16 .real (value16 x)=value32 (FP.cast .fp32 .ieeeValue x) := rfl
  have mul32 (a b : FP.Value .fp32) :
      (profile rest).binary p32 .real .mul (value32 a) (value32 b)=value32 (FP.mul .ieeeValue a b) := rfl
  have narrow (a : FP.Value .fp32) :
      (profile rest).cast none .real .bf16 (value32 a)=value16 (FP.cast .bf16 .ieeeValue a) := rfl
  have idc (a : Carrier) : (profile rest).cast none .bf16 .bf16 a=a := rfl
  have mul16 (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
  have sigmoid_zero : (profile rest).unary p32 .sigmoid (value32 zero32)=value32 half32 :=
    MoETopKRenorm.sigmoid_zero (extra rest) p32
  cases active
  · simp only [Bool.false_eq_true,if_false,activationWith,siluWith,cast,widen_zero,sigmoid_zero,mul32,narrow,mul16,idc]
    exact congrArg value16 (by decide +kernel)
  · simp only [if_pos rfl,if_true,activationWith,siluWith,cast,gate_cast,sigmoid_gate,mul32,narrow,mul16,idc]
    exact congrArg value16 (by decide +kernel)

theorem sparse_activation (rest : Algebra Carrier) (s : State Carrier) (sample : SampleMemory s.mem)
    (token slot : Nat) (p : Probability s token slot) (j : Fin 640) :
    inputActivation (profile rest) (dot16 (extra rest)) s token slot (0,j,PUnit.unit)=
      value16 (singleWord (if slot=0 then activatedWord else zero16) j.val) := by
  unfold inputActivation
  rw [gate_value rest s sample token slot p,up_value rest s sample token slot p]
  by_cases active : slot=0 ∧ j.val=0
  · simp only [if_pos active,singleWord,if_pos active.1,if_pos active.2]
    exact activated_words rest Bool.true
  · have zero : singleWord (if slot=0 then activatedWord else zero16) j.val=zero16 := by
      by_cases nz : slot=0
      · have jn : j.val≠0 := fun h=>active ⟨nz,h⟩
        simp [singleWord,nz,jn]
      · simp [singleWord,nz]
    rw [if_neg active,if_neg active,zero]
    exact activated_words rest Bool.false

theorem delta_word (rest : Algebra Carrier) (s : State Carrier) (sample : SampleMemory s.mem)
    (token slot : Nat) (p : Probability s token slot) :
    inputDelta (profile rest) (dot16 (extra rest)) s token slot (0,0,PUnit.unit)=
      value16 (if slot=0 then candidateWord else zero16) := by
  let act := inputActivation (profile rest) (dot16 (extra rest)) s token slot
  let down := MoETopKRenorm.downInput s.mem slot
  have prod := ordered_words (extra rest) act down (0:Fin 1) (0:Fin 2048)
    (fun j=>singleWord (if slot=0 then activatedWord else zero16) j.val)
    (fun j=>singleWord (if slot=0 then two16 else zero16) j.val)
    (sparse_activation rest s sample token slot p) (down_sparse s.mem sample slot)
  change dot16 (extra rest) act down (0,0,PUnit.unit)=_ at prod
  have lifted := congrArg (fun v : Carrier=>(profile rest).cast none .fp32 .bf16 v) prod
  refine lifted.trans ?_
  by_cases active : slot=0
  · simp only [if_pos active]
    have prod : FP.add .ieeeValue zero32
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue activatedWord) (FP.cast .fp32 .ieeeValue two16))=
        FP.cast .fp32 .ieeeValue candidateWord := by decide +kernel
    rw [sparse_dot 639 _ _ _ prod (by decide +kernel)]
    exact congrArg value16 (by decide +kernel)
  · simp only [if_neg active]
    rw [sparse_dot 639 zero16 zero16 zero32 (by decide +kernel) zero_add_zero]
    exact congrArg value16 narrow_zero

#axiomsClean delta_word
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput

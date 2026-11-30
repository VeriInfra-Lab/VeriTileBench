import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Formula
import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Words

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax
  (profile dot32 read_written strict_scale third_div round_probability third16 sample16 sample32 three third)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure SampleMemory (mem : RegionName → Nat → Cell Carrier) : Prop where
  query : ∀ k, mem "q" k=Cell.mk .bf16 (value16 zero16)
  key : ∀ k, mem "k" k=Cell.mk .bf16 (value16 zero16)
  data : ∀ k, mem "v" k=Cell.mk .bf16 (value16 (dataWord (k/width)))

def selectedRow (n : Nat) : Fin (n+3) := ⟨2,by omega⟩
def focus (n : Nat) : TileIndex [n+3,width] := (selectedRow n,0,PUnit.unit)

theorem value_load (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (i : Fin seq) (j : Fin width) :
    vValues rest seq mem (i,j,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue (dataWord i.val)) := by
  have index : (i.val*width+j.val)/width=i.val := by
    change (i.val*128+j.val)/128=i.val
    have jbound := j.isLt
    change j.val<128 at jbound
    omega
  simp only [vValues,sample.data,read_written,index]
  rfl

theorem zero_dot (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (r k : Fin seq) :
    dot32 (qValues rest seq mem) (kValues rest seq mem) (r,k,PUnit.unit)=value32 zero32 := by
  have zero : (profile rest).cast p32 .bf16 .real (value16 zero16)=value32 zero32 :=
    congrArg value32 widen_zero
  have q : (fun j : Fin width=>(qValues rest seq mem (r,j,PUnit.unit)).2)=fun _=>zero32 := by
    funext j
    simp only [qValues,sample.query,read_written,zero]
    rfl
  have k : (fun j : Fin width=>(kValues rest seq mem (j,k,PUnit.unit)).2)=fun _=>zero32 := by
    funext j
    simp only [kValues,sample.key,read_written,zero]
    rfl
  have g := congrArg₂ (fun f h : Fin width → FP.Value .fp32 => value32
    ((List.finRange width).foldl (fun a j=>FP.add .ieeeValue a (FP.mul .ieeeValue (f j) (h j))) zero32)) q k
  exact g.trans (by decide +kernel)

theorem masked_score (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (j : Fin (n+3)) :
    scores rest (n+3) mem (selectedRow n,j,PUnit.unit)=value32 (scoreWord j.val) := by
  have scaleValue : scale rest=value32 scaleWord := strict_scale rest
  have zero : (profile rest).literal p32 .real 0=value32 zero32 := literal_zero rest p32
  have blocked : (selectedRow n).val<j.val ↔ ¬j.val<3 := by
    change 2<j.val ↔ ¬j.val<3
    omega
  unfold scores scaledScores
  dsimp only
  rw [zero_dot rest (n+3) mem sample (selectedRow n) j,scaleValue,zero]
  by_cases h : j.val<3
  · have enabled : ¬(selectedRow n).val<j.val := fun h'=>blocked.mp h' h
    rw [scoreWord,if_pos h,if_neg enabled]
    change value32 (FP.add .ieeeValue (FP.mul .ieeeValue zero32 scaleWord) zero32)=_
    decide +kernel
  · rw [scoreWord,if_neg h,if_pos (blocked.mpr h)]
    change value32 (FP.add .ieeeValue (FP.mul .ieeeValue zero32 scaleWord) inf32)=_
    decide +kernel

theorem selected_max (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) :
    (profile rest).reduceMax p32 (shape:=[n+3,n+3]) 1 Bool.true (scores rest (n+3) mem)
      (selectedRow n,0,PUnit.unit)=value32 zero32 := by
  let s := scores rest (n+3) mem
  have lane : (fun j : Fin (n+3)=>(s (selectedRow n,j,PUnit.unit)).2)=fun j=>scoreWord j.val := by
    funext j
    exact congrArg Prod.snd (masked_score rest n mem sample j)
  have fold := congrArg (fun f : Fin (n+3) → FP.Value .fp32=>value32
    ((List.finRange (n+3)).foldl (fun a j=>FP.MaximumExact.maximumValue a (f j)) inf32)) lane
  exact (maximum_row rest p32 s (selectedRow n)).trans (fold.trans (congrArg value32 (max_words n)))

theorem selected_exp (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (j : Fin (n+3)) :
    exponentials rest (n+3) mem (selectedRow n,j,PUnit.unit)=value32 (expWord j.val) := by
  have difference := congrArg₂ ((profile rest).binary p32 .real .sub)
    (masked_score rest n mem sample j) (selected_max rest n mem sample)
  have same := congrArg ((profile rest).unary p32 .exp) difference
  refine same.trans ?_
  change value32 (FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue (scoreWord j.val) zero32))=_
  by_cases h : j.val<3 <;> simp only [scoreWord,expWord,h,if_true,if_false,zero_sub_zero,inf_sub_zero,exp_zero,exp_inf]

theorem selected_sum (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) :
    (profile rest).reduceSum p32 (shape:=[n+3,n+3]) 1 Bool.true (exponentials rest (n+3) mem)
      (selectedRow n,0,PUnit.unit)=value32 three := by
  let e := exponentials rest (n+3) mem
  have lane : (fun j : Fin (n+3)=>(e (selectedRow n,j,PUnit.unit)).2)=fun j=>expWord j.val := by
    funext j
    exact congrArg Prod.snd (selected_exp rest n mem sample j)
  have fold := congrArg (fun f : Fin (n+3) → FP.Value .fp32=>value32
    ((List.finRange (n+3)).foldl (fun a j=>FP.add .ieeeValue a (f j)) zero32)) lane
  exact (sum_row rest p32 e (selectedRow n)).trans (fold.trans (congrArg value32 (sum_words n)))

theorem selected_probability (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (j : Fin (n+3)) :
    probabilities rest (n+3) mem (selectedRow n,j,PUnit.unit)=value32 (probabilityWord j.val) := by
  have same := congrArg₂ ((profile rest).binary p32 .real .div)
    (selected_exp rest n mem sample j) (selected_sum rest n mem sample)
  refine same.trans ?_
  by_cases h : j.val<3
  · simp only [expWord,probabilityWord,h,if_true]
    exact congrArg value32 third_div
  · simp only [expWord,probabilityWord,h,if_false]
    exact congrArg value32 (by decide +kernel : FP.div .ieeeValue zero32 three=zero32)

theorem selected_narrow (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (j : Fin (n+3)) :
    narrowProbabilities rest (n+3) mem (selectedRow n,j,PUnit.unit)=
      value16 (if j.val<3 then third16 else zero16) := by
  have same := congrArg ((profile rest).cast none .real .bf16) (selected_probability rest n mem sample j)
  refine same.trans ?_
  change value16 (FP.cast .bf16 .ieeeValue (probabilityWord j.val))=_
  by_cases h : j.val<3
  · simp only [probabilityWord,h,if_true,round_probability]
  · simp only [probabilityWord,h,if_false]
    exact congrArg value16 (by decide +kernel : FP.cast .bf16 .ieeeValue zero32=zero16)

theorem selected_original (rest : Algebra Carrier) (n : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) :
    originalResult rest (n+3) mem (focus n)=value16 (FP.Value.ofBits .bf16 0x3e2d) := by
  have a : (fun j : Fin (n+3)=>(probabilities rest (n+3) mem (selectedRow n,j,PUnit.unit)).2)
      =fun j=>probabilityWord j.val := by
    funext j
    exact congrArg Prod.snd (selected_probability rest n mem sample j)
  have b : (fun j : Fin (n+3)=>(vValues rest (n+3) mem (j,0,PUnit.unit)).2)=
      fun j=>FP.cast .fp32 .ieeeValue (dataWord j.val) := by
    funext j
    exact congrArg Prod.snd (value_load rest (n+3) mem sample j 0)
  have same := congrArg₂ (fun f g : Fin (n+3) → FP.Value .fp32=>value16
    (FP.cast .bf16 .ieeeValue ((List.finRange (n+3)).foldl
      (fun w j=>FP.add .ieeeValue w (FP.mul .ieeeValue (f j) (g j))) zero32))) a b
  exact same.trans (congrArg value16 (dot_words n))

#axiomsClean selected_original
#axiomsClean selected_narrow
end
end VeriTile.Triton.FP.AttentionBF16Accum

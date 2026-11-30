import bench.bug_detection.tasks.ben_online_softmax.Proofs.FP.BlockProjection
import bench.bug_detection.tasks.ben_online_softmax.Proofs.FP.OriginalValues

namespace VeriTile.Triton.FP.OnlineSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def activeScore (block : Nat) (j : Fin 16) : FP.Value .fp32 :=
  if block=0 ∧ j.val<3 then zero32 else inf32

def blockExp (block : Nat) (j : Fin 16) : FP.Value .fp32 :=
  if block=0 ∧ j.val<3 then one32 else zero32

def keyValue (block : Nat) (j : Fin 16) : FP.Value .fp32 :=
  if block=0 ∧ j.val=0 then sample32 else zero32

structure Selected (block : Nat) (acc : Accumulator) : Prop where
  maximum : acc.max (selectedRow,0,PUnit.unit)=value32 (if block=0 then inf32 else zero32)
  normalizer : acc.sum (selectedRow,0,PUnit.unit)=value32 (if block=0 then zero32 else three)
  value : acc.numerator (selectedRow,0,PUnit.unit)=value32 (if block=0 then zero32 else sample32)

theorem initial_selected (rest : Algebra Carrier) : Selected 0 (initialAccumulator rest) := by
  constructor
  · rfl
  · exact literal_zero rest p32
  · exact literal_zero rest p32

theorem selected_score (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (k : Fin 16) :
    blockLogits rest mem head block (selectedRow,k,PUnit.unit)=value32 (activeScore block k) := by
  let a := Generic.qValues mem 64 128 head
  let b := blockKey mem head block
  have left (j : Fin 128) : a (selectedRow,j,PUnit.unit)=value16 zero16 := by
    simp only [a,Generic.qValues,sample.q,read_written]
  have right (j : Fin 128) : b (j,k,PUnit.unit)=value16 zero16 := by
    simp only [b,blockKey,sample.k,read_written]
  have product : dot16 rest a b (selectedRow,k,PUnit.unit)=value32 zero32 :=
    (ordered_words rest a b selectedRow k (fun _=>zero16) (fun _=>zero16) left right).trans
      (congrArg value32 (dot_zero 128))
  have active : (selectedRow.val<block*16+k.val) ↔ ¬(block=0 ∧ k.val<3) := by
    change 2<block*16+k.val ↔ ¬(block=0 ∧ k.val<3)
    omega
  unfold blockLogits
  try dsimp only
  have zero : (profile rest).literal p32 .real 0=value32 zero32 :=
    literal_zero rest p32
  rw [product,strict_scale,zero]
  by_cases blocked : selectedRow.val<block*16+k.val
  · rw [if_pos blocked,activeScore,if_neg (active.mp blocked)]
    change value32 (FP.add .ieeeValue
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue zero32)) scaleWord) inf32)=_
    decide +kernel
  · have visible : block=0 ∧ k.val<3 := not_not.mp (fun h=>blocked (active.mpr h))
    rw [if_neg blocked,activeScore,if_pos visible]
    change value32 (FP.add .ieeeValue
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue zero32)) scaleWord) zero32)=_
    decide +kernel

theorem selected_block_value (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (limit : block<4) (k : Fin 16) :
    blockValue rest mem head block (k,0,PUnit.unit)=value32 (keyValue block k) := by
  have small := k.isLt
  have outer : ((head*64+(block*16+k.val))*128+(0 : Fin 128).val)/128%64=block*16+k.val := by
    change ((head*64+(block*16+k.val))*128+0)/128%64=block*16+k.val
    omega
  have first : (block*16+k.val=0) ↔ (block=0 ∧ k.val=0) := by omega
  simp only [blockValue,sample.v,read_written,outer,valueWord,first,keyValue]
  by_cases h : block=0 ∧ k.val=0
  · simp only [h,if_true, and_self]
    exact congrArg value32 sample_widen
  · simp only [h,if_false]
    exact congrArg value32 widen_zero

theorem block_word_max (block : Nat) :
    (List.finRange 16).foldl (fun a j=>FP.MaximumExact.maximumValue a (activeScore block j)) inf32=
      (if block=0 then zero32 else inf32) := by
  by_cases first : block=0
  · subst block
    decide +kernel
  · simp only [first, false_and,if_false,activeScore]
    decide +kernel

theorem block_max_at (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (acc : Accumulator)
    (inv : Selected block acc) :
    blockNextMax rest mem head block acc (selectedRow,0,PUnit.unit)=value32 zero32 := by
  let s := blockLogits rest mem head block
  have rows : (fun k : Fin 16=>(s (selectedRow,k,PUnit.unit)).2)=activeScore block := by
    funext k
    exact congrArg Prod.snd (selected_score rest mem sample head block k)
  have folded := congrArg (fun f : Fin 16 → FP.Value .fp32 => value32
    ((List.finRange 16).foldl (fun a j=>FP.MaximumExact.maximumValue a (f j)) inf32)) rows
  have reduced : (profile rest).reduceMax p32 (shape:=[64,16]) 1 Bool.true (blockLogits rest mem head block)
      (selectedRow,0,PUnit.unit)=value32 (if block=0 then zero32 else inf32) :=
    (maximum_row rest p32 s selectedRow).trans (folded.trans (congrArg value32 (block_word_max block)))
  have same := congrArg₂ ((profile rest).binary p32 .real .max) inv.maximum reduced
  refine same.trans ?_
  by_cases h : block=0
  · simp only [h,if_true]
    exact congrArg value32 max_inf_zero
  · simp only [h,if_false]
    exact congrArg value32 max_zero_inf

theorem alpha_at (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (acc : Accumulator)
    (inv : Selected block acc) :
    blockAlpha rest mem head block acc (selectedRow,0,PUnit.unit)=value32 (if block=0 then zero32 else one32) := by
  unfold blockAlpha
  try dsimp only
  rw [inv.maximum,block_max_at rest mem sample head block acc inv]
  change value32 (FP.ExponentialExact.tlExp (expResidual rest)
    (FP.sub .ieeeValue (if block=0 then inf32 else zero32) zero32))=_
  by_cases h : block=0 <;> simp only [h,if_pos,if_neg,if_true,if_false,and_self,inf_sub_zero,zero_sub_zero,exp_zero,exp_inf]

theorem block_weight_at (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (acc : Accumulator)
    (inv : Selected block acc) (j : Fin 16) :
    blockWeights rest mem head block acc (selectedRow,j,PUnit.unit)=value32 (blockExp block j) := by
  unfold blockWeights
  try dsimp only
  rw [selected_score rest mem sample head block j,block_max_at rest mem sample head block acc inv]
  change value32 (FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue (activeScore block j) zero32))=_
  by_cases h : block=0 ∧ j.val<3 <;>
    simp only [h,activeScore,blockExp,if_pos,if_neg,if_true,if_false,and_self,zero_sub_zero,inf_sub_zero,exp_zero,exp_inf]

theorem block_sum_words (block : Nat) :
    (List.finRange 16).foldl (fun a j=>FP.add .ieeeValue a (blockExp block j)) zero32=
      (if block=0 then three else zero32) := by
  by_cases first : block=0
  · subst block
    decide +kernel
  · simp only [blockExp,first,false_and,if_false]
    decide +kernel

theorem block_dot_words (block : Nat) :
    (List.finRange 16).foldl (fun a j=>FP.add .ieeeValue a
      (FP.mul .ieeeValue (blockExp block j) (keyValue block j))) zero32 =
      (if block=0 then sample32 else zero32) := by
  by_cases first : block=0
  · subst block
    decide +kernel
  · simp only [blockExp,keyValue,first,false_and,if_false]
    decide +kernel

private theorem weighted_normalizer (rest : Algebra Carrier) (block : Nat) :
    (profile rest).binary p32 .real .add ((profile rest).binary p32 .real .mul
      (value32 (if block=0 then zero32 else three))
      (value32 (if block=0 then zero32 else one32)))
      (value32 (if block=0 then three else zero32))=value32 three := by
  change value32 (FP.add .ieeeValue
    (FP.mul .ieeeValue (if block=0 then zero32 else three) (if block=0 then zero32 else one32))
    (if block=0 then three else zero32))=value32 three
  by_cases first : block=0
  · simp only [first,if_true]
    decide +kernel
  · simp only [first,if_false]
    decide +kernel

theorem block_sum_at (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (acc : Accumulator)
    (inv : Selected block acc) :
    blockNextSum rest mem head block acc (selectedRow,0,PUnit.unit)=value32 three := by
  let e := blockWeights rest mem head block acc
  have lanes : (fun k : Fin 16=>(e (selectedRow,k,PUnit.unit)).2)=blockExp block := by
    funext k
    exact congrArg Prod.snd (block_weight_at rest mem sample head block acc inv k)
  have folded := congrArg (fun f : Fin 16 → FP.Value .fp32=>value32
    ((List.finRange 16).foldl (fun a k=>FP.add .ieeeValue a (f k)) zero32)) lanes
  have total : (profile rest).reduceSum p32 (shape:=[64,16]) 1 Bool.true (blockWeights rest mem head block acc)
      (selectedRow,0,PUnit.unit)=value32 (if block=0 then three else zero32) :=
    (sum_row rest p32 e selectedRow).trans (folded.trans (congrArg value32 (block_sum_words block)))
  have weighted := congrArg₂ ((profile rest).binary p32 .real .mul)
    inv.normalizer (alpha_at rest mem sample head block acc inv)
  exact (congrArg₂ ((profile rest).binary p32 .real .add) weighted total).trans
    (weighted_normalizer rest block)

private theorem weighted_sample (rest : Algebra Carrier) (block : Nat) :
    (profile rest).binary p32 .real .add ((profile rest).binary p32 .real .mul
      (value32 (if block=0 then zero32 else sample32))
      (value32 (if block=0 then zero32 else one32)))
      (value32 (if block=0 then sample32 else zero32))=value32 sample32 := by
  change value32 (FP.add .ieeeValue
    (FP.mul .ieeeValue (if block=0 then zero32 else sample32) (if block=0 then zero32 else one32))
    (if block=0 then sample32 else zero32))=value32 sample32
  by_cases first : block=0
  · simp only [first,if_true]
    decide +kernel
  · simp only [first,if_false]
    decide +kernel

theorem block_numerator_at (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head block : Nat) (limit : block<4) (acc : Accumulator)
    (inv : Selected block acc) :
    blockNextNumerator rest mem head block acc (selectedRow,0,PUnit.unit)=value32 sample32 := by
  let weights := blockWeights rest mem head block acc
  let values := blockValue rest mem head block
  have l : (fun j : Fin 16=>(weights (selectedRow,j,PUnit.unit)).2)=blockExp block := by
    funext j
    exact congrArg Prod.snd (block_weight_at rest mem sample head block acc inv j)
  have r : (fun j : Fin 16=>(values (j,0,PUnit.unit)).2)=keyValue block := by
    funext j
    exact congrArg Prod.snd (selected_block_value rest mem sample head block limit j)
  have dot_at : dot32 weights values (selectedRow,0,PUnit.unit)=
      value32 (if block=0 then sample32 else zero32) := by
    have folded := congrArg₂ (fun f g : Fin 16 → FP.Value .fp32 =>
      value32 ((List.finRange 16).foldl (fun a j=>FP.add .ieeeValue a (FP.mul .ieeeValue (f j) (g j))) zero32))
      l r
    exact folded.trans (congrArg value32 (block_dot_words block))
  have weighted := congrArg₂ ((profile rest).binary p32 .real .mul)
    inv.value (alpha_at rest mem sample head block acc inv)
  have same := congrArg₂ ((profile rest).binary p32 .real .add) weighted dot_at
  exact same.trans (weighted_sample rest block)

theorem selected_step (rest : Algebra Carrier) (head block : Nat) (limit : block<4) (acc : Accumulator)
    (s : State Carrier) (given : BlockRegisters rest head acc s) (sample : SampleMemory s.mem)
    (inv : Selected block acc) : Selected (block+1) (nextAccumulator rest head block acc s given) := by
  have maxValue := (block_max_source rest head block acc s given selectedRow).trans
    (block_max_at rest s.mem sample head block acc inv)
  have sumValue := (block_sum_source rest head block acc s given selectedRow).trans
    (block_sum_at rest s.mem sample head block acc inv)
  have numerator := (block_numerator_source rest head block acc s given selectedRow 0).trans
    (block_numerator_at rest s.mem sample head block limit acc inv)
  have positive : block+1≠0 := Nat.succ_ne_zero block
  exact ⟨by simpa only [positive,if_false] using maxValue,
    by simpa only [positive,if_false] using sumValue,
    by simpa only [positive,if_false] using numerator⟩

#axiomsClean selected_step
end
end VeriTile.Triton.FP.OnlineSoftmax

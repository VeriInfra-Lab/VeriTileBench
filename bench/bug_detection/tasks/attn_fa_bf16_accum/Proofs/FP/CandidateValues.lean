import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Values

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (profile read_written third16 sample16)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev roundedOutput := FP.Value.ofBits .bf16 0x3e2e

def accumulatorWord (key : Nat) := if key=0 then zero16 else roundedOutput

def narrowWord (key : Nat) := if key<3 then third16 else zero16

structure StoredRows (mem : RegionName → Nat → Cell Carrier) (seq : Nat) : Prop where
  probability : ∀ key<seq, mem "probabilities" (2*seq+key)=Cell.mk .bf16 (value16 (narrowWord key))
  data : ∀ k, mem "v" k=Cell.mk .bf16 (value16 (dataWord (k/width)))

theorem initial_word (rest : Algebra Carrier) (n : Nat) :
    zeroAccumulator rest (n+3) (focus n)=value16 (accumulatorWord 0) := by
  have zero : (profile rest).literal none .real 0=value32 zero32 := literal_zero rest none
  simp only [zeroAccumulator,zero,accumulatorWord,if_pos rfl,if_true]
  exact congrArg value16 (by decide +kernel : FP.cast .bf16 .ieeeValue zero32=zero16)

theorem accumulation_word (key : Nat) :
    FP.add .ieeeValue (accumulatorWord key) (FP.mul .ieeeValue (narrowWord key) (dataWord key))=
      roundedOutput := by
  rcases eq_or_ne key 0 with rfl|nonzero
  · decide +kernel
  · by_cases active : key<3
    · simp only [accumulatorWord,narrowWord,dataWord,nonzero,active,if_true,if_false]
      decide +kernel
    · simp only [accumulatorWord,narrowWord,dataWord,nonzero,active,if_false]
      decide +kernel

theorem selected_candidate_step (rest : Algebra Carrier) (n key : Nat) (inside : key<n+3)
    (mem : RegionName → Nat → Cell Carrier) (stored : StoredRows mem (n+3))
    (acc : Values Carrier .bf16 [n+3,width]) (word : acc (focus n)=value16 (accumulatorWord key)) :
    nextAccumulator rest (n+3) mem key acc (focus n)=value16 (accumulatorWord (key+1)) := by
  have value : mem "v" (key*width+(0:Fin width).val)=Cell.mk .bf16 (value16 (dataWord key)) := by
    have index : (key*width+(0:Fin width).val)/width=key := by
      change key*128/128=key
      simp
    rw [stored.data,index]
  have written := stored.probability key inside
  change (profile rest).cast none .bf16 .bf16 ((profile rest).binary p32 .bf16 .add
    (acc (focus n)) ((profile rest).binary p32 .bf16 .mul
      ((mem "probabilities" (2*(n+3)+key)).read .bf16) ((mem "v" (key*width+(0:Fin width).val)).read .bf16)))=_
  rw [word,written,value,read_written,read_written]
  have increment : key+1≠0 := Nat.succ_ne_zero key
  simp only [accumulatorWord,increment,if_false] at ⊢
  change value16 (FP.add .ieeeValue (accumulatorWord key)
    (FP.mul .ieeeValue (narrowWord key) (dataWord key)))=value16 roundedOutput
  exact congrArg value16 (accumulation_word key)

#axiomsClean selected_candidate_step
end
end VeriTile.Triton.FP.AttentionBF16Accum

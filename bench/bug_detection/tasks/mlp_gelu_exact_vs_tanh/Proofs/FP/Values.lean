import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Source
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertValues

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
open VeriTile.Triton.FP.MoETopKRenorm (singleWord sparse_dot read_word)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def xWord (i : Nat) := singleWord one16 (i%2048)

structure Sample (mem : RegionName → Nat → Cell Carrier) : Prop where
  x : ∀ i, mem "x" i=Cell.mk .bf16 (value16 (xWord i))
  gate : ∀ i, mem "gate" i=Cell.mk .bf16 (value16 (singleWord gateWord i))
  up : ∀ i, mem "up" i=Cell.mk .bf16 (value16 (singleWord one16 i))
  down : ∀ i, mem "down" i=Cell.mk .bf16 (value16 (singleWord one16 i))

def gTile (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) : Values Carrier .bf16 [16,1024] :=
  projected (profile rest) (dot16 rest) (inputTile mem) (firstWeight mem "gate")

def uTile (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) : Values Carrier .bf16 [16,1024] :=
  projected (profile rest) (dot16 rest) (inputTile mem) (firstWeight mem "up")

def gatedTile (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .bf16 [16,1024] :=
  gated (profile rest) candidate (gTile rest mem) (uTile rest mem)

def outTile (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .bf16 [16,2048] :=
  projected (profile rest) (dot16 rest) (gatedTile rest candidate mem) (downWeight mem)

theorem x_sparse (mem : RegionName → Nat → Cell Carrier) (sample : Sample mem)
    (r : Fin 16) (i : Fin 2048) :
    inputTile mem (r,i,PUnit.unit)=value16 (singleWord one16 i.val) := by
  have pos:=i.isLt
  have mod : (r.val*2048+i.val)%2048=i.val := by omega
  simp only [inputTile,sample.x,read_word,xWord,mod]

theorem first_sparse (mem : RegionName → Nat → Cell Carrier) (zone : RegionName) (w : FP.Value .bf16)
    (weights : ∀ i, mem zone i=Cell.mk .bf16 (value16 (singleWord w i)))
    (i : Fin 2048) (j : Fin 1024) :
    firstWeight mem zone (i,j,PUnit.unit)=value16 (singleWord (singleWord w j.val) i.val) := by
  have no : j.val*2048+i.val=0 ↔ j.val=0 ∧ i.val=0 := by omega
  simp only [firstWeight,weights,read_word,singleWord,no]
  by_cases hi : i.val=0 <;> simp [hi]

theorem first_dot (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : Sample mem) (zone : RegionName) (w : FP.Value .bf16)
    (weights : ∀ i, mem zone i=Cell.mk .bf16 (value16 (singleWord w i)))
    (r : Fin 16) (j : Fin 1024)
    (product : FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16) (FP.cast .fp32 .ieeeValue w))=
        FP.cast .fp32 .ieeeValue w)
    (keep : FP.add .ieeeValue (FP.cast .fp32 .ieeeValue w) zero32=FP.cast .fp32 .ieeeValue w)
    (narrow : FP.cast .bf16 .ieeeValue (FP.cast .fp32 .ieeeValue w)=w) :
    projected (profile rest) (dot16 rest) (inputTile mem) (firstWeight mem zone) (r,j,PUnit.unit)=
      value16 (singleWord w j.val) := by
  have exactDot := ordered_words rest (inputTile mem) (firstWeight mem zone) r j
    (fun i=>singleWord one16 i.val) (fun i=>singleWord (singleWord w j.val) i.val)
    (x_sparse mem sample r) (fun i=>first_sparse mem zone w weights i j)
  change dot16 rest (inputTile mem) (firstWeight mem zone) (r,j,PUnit.unit)=_ at exactDot
  unfold projected
  dsimp only
  rw [exactDot]
  by_cases column : j.val=0
  · have jWord : singleWord w j.val=w := if_pos column
    rw [jWord,sparse_dot 2047 _ _ _ product keep]
    exact congrArg value16 narrow
  · have jWord : singleWord w j.val=zero16 := if_neg column
    rw [jWord,sparse_dot 2047 one16 zero16 zero32 (by decide +kernel) zero_add_zero]
    exact congrArg value16 narrow_zero

theorem gate_word (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (sample : Sample mem)
    (r : Fin 16) (j : Fin 1024) :
    gTile rest mem (r,j,PUnit.unit)=value16 (singleWord gateWord j.val) :=
  first_dot rest mem sample "gate" gateWord sample.gate r j (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem up_word (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (sample : Sample mem)
    (r : Fin 16) (j : Fin 1024) :
    uTile rest mem (r,j,PUnit.unit)=value16 (singleWord one16 j.val) :=
  first_dot rest mem sample "up" one16 sample.up r j (by decide +kernel) (by decide +kernel) (by decide +kernel)

def gatedWord (candidate : Bool) : FP.Value .bf16 :=
  if candidate then candidateValue else FP.Value.ofBits .bf16 0x8000

theorem exact_gated (rest : Algebra Carrier) (candidate active : Bool) :
    let g := value16 (if active then gateWord else zero16)
    let u := value16 (if active then one16 else zero16)
    let M := profile rest
    M.cast none .bf16 .bf16 (M.binary p32 .bf16 .mul (M.cast none .real .bf16 (gelu M candidate g)) u)=
      value16 (if active then gatedWord candidate else zero16) := by
  have mul (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
  have idc (v : Carrier) : (profile rest).cast none .bf16 .bf16 v=v := rfl
  have src (c a : Bool) :
      let g := if a then gateWord else zero16
      let scalar := if a then (if c then erfValue else tanhValue) else zero32
      (profile rest).cast none .real .bf16 (gelu (profile rest) c (value16 g))=value16 (afterGelu g scalar) := by
    cases c
    · exact gelu_narrow_word rest Bool.false _ _ (tanh_gate_or_zero rest a)
    · exact gelu_narrow_word rest Bool.true _ _ (erf_gate_or_zero rest a)
  dsimp only
  rw [src candidate active,mul,idc]
  cases candidate <;> cases active <;> apply congrArg value16 <;> decide +kernel

theorem gated_sparse (rest : Algebra Carrier) (candidate : Bool)
    (mem : RegionName → Nat → Cell Carrier) (sample : Sample mem) (r : Fin 16) (j : Fin 1024) :
    gatedTile rest candidate mem (r,j,PUnit.unit)=value16 (singleWord (gatedWord candidate) j.val) := by
  unfold gatedTile gated
  rw [gate_word rest mem sample,up_word rest mem sample]
  by_cases contributes : j.val=0
  · simp only [singleWord,if_pos contributes]
    exact exact_gated rest candidate Bool.true
  · simp only [singleWord,if_neg contributes]
    exact exact_gated rest candidate Bool.false

theorem selected_down (mem : RegionName → Nat → Cell Carrier) (sample : Sample mem) (j : Fin 1024) :
    downWeight mem (j,0,PUnit.unit)=value16 (singleWord one16 j.val) := by
  simp only [downWeight,show (0:Fin 2048).val=0 by rfl,Nat.zero_mul,Nat.zero_add,sample.down,read_word]

def expected (candidate : Bool) : FP.Value .bf16 := if candidate then candidateValue else zero16

theorem output_word (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier)
    (sample : Sample mem) :
    outTile rest candidate mem (0,0,PUnit.unit)=value16 (expected candidate) := by
  have product := ordered_words rest (gatedTile rest candidate mem) (downWeight mem) (0 : Fin 16) (0 : Fin 2048)
    (fun j=>singleWord (gatedWord candidate) j.val) (fun j=>singleWord one16 j.val)
    (gated_sparse rest candidate mem sample 0) (selected_down mem sample)
  change dot16 rest (gatedTile rest candidate mem) (downWeight mem) (0,0,PUnit.unit)=_ at product
  unfold outTile projected
  dsimp only
  rw [product]
  cases candidate
  · rw [sparse_dot 1023 (gatedWord Bool.false) one16 zero32 (by decide +kernel) zero_add_zero]
    exact congrArg value16 narrow_zero
  · let word := FP.cast .fp32 .ieeeValue candidateValue
    have first : FP.add .ieeeValue zero32
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (gatedWord Bool.true)) (FP.cast .fp32 .ieeeValue one16))=word := by
      decide +kernel
    have keep : FP.add .ieeeValue word zero32=word := by decide +kernel
    rw [sparse_dot 1023 (gatedWord Bool.true) one16 word first keep]
    exact congrArg value16 (by decide +kernel)

#axiomsClean output_word
end
end VeriTile.Triton.FP.GeluComparison

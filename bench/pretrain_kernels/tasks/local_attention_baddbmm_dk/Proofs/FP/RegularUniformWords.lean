import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradNumerics

namespace VeriTile.Triton.FP.BaddbmmMask.RegularUniform
open VeriTile Triton
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

def seed : Fin 128 := 22

def probability (candidate : Bool) (k : Fin 128) :=
  KeyGradient.probability32 candidate seed k

def roundedSum (candidate : Bool) :=
  (List.finRange 128).foldl
    (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue one32 (probability candidate k))) zero32

def active (candidate : Bool) (k : Fin 128) :=
  FP.mul .ieeeValue (FP.sub .ieeeValue one32 (roundedSum candidate)) (probability candidate k)

def scale (value : FP.Value .fp32) :=
  FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue value)
    (FP.cast .bf16 .ieeeValue (scaleWord Bool.false))

def keyColumn (q : Fin 128) :=
  if q=seed then scale (active Bool.false 0) else zero16

def queryRow (k : Fin 128) := scale (active Bool.false k)

def keyDotWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x33bd0000
def queryDotWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0xb587d800

theorem candidate_sum : roundedSum Bool.true=one32 := by decide +kernel

theorem candidate_zero (k : Fin 128) : active Bool.true k=zero32 := by
  unfold active
  rw [candidate_sum,show FP.sub .ieeeValue one32 one32=zero32 by decide +kernel]
  exact KeyGradient.zero_gradient Bool.true seed k

theorem key_dot : wordDot 128 (fun _=>qUniform) keyColumn=keyDotWord := by decide +kernel

def queryLane (k : Fin 128) : FP.Value .bf16 :=
  if k.val<23 then FP.Value.ofBits .bf16 0x303d else zero16

theorem query_lane (k : Fin 128) : queryRow k=queryLane k := by
  have count : Causal.count Bool.false seed=23 := by decide +kernel
  have sum : roundedSum Bool.false=FP.Value.ofBits .fp32 0x3f7ffffd := by decide +kernel
  have exp : Causal.exponent Bool.false seed k=if k.val<23 then one32 else zero32 := by
    by_cases h : k.val<23
    · have nh : ¬22<k.val := by omega
      simp [Causal.exponent,Causal.keeps,Causal.masked,Causal.favorsMask,seed,h,nh]
    · have nh : 22<k.val := by omega
      simp [Causal.exponent,Causal.keeps,Causal.masked,Causal.favorsMask,seed,h,nh]
  unfold queryRow scale active probability KeyGradient.probability32 queryLane
  rw [sum,count,exp]
  by_cases h : k.val<23 <;> simp only [h,if_true,if_false] <;> decide +kernel

private def activeProduct : FP.Value .fp32 := FP.Value.ofBits .fp32 0xb33d0000

private def afterActive (lanes : Nat) : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (-(lanes : Rat) * 189 / 4294967296)

private theorem active_step : ∀ i : Fin 23,
    FP.add .ieeeValue (afterActive i.val) activeProduct=afterActive (i.val+1) := by decide +kernel

private theorem active_fold {ι : Type} (terms : List ι) (start : Nat) (inside : start+terms.length≤23) :
    terms.foldl (fun acc _=>FP.add .ieeeValue acc activeProduct) (afterActive start)=
      afterActive (start+terms.length) := by
  induction terms generalizing start with
  | nil => simp
  | cons j terms ih =>
    have size : start<23 := by simp only [List.length_cons] at inside; omega
    have step := active_step ⟨start,size⟩
    simp only [Fin.val_mk] at step
    rw [List.foldl_cons,step]
    have h : start+1+terms.length≤23 := by simp only [List.length_cons] at inside; omega
    rw [ih (start+1) h]
    congr 1
    simp only [List.length_cons]
    omega

private theorem foldl_agrees {ι α : Type} (items : List ι) (f g : α → ι → α)
    (agree : ∀ i ∈ items, ∀ acc, f acc i=g acc i) (acc : α) :
    items.foldl f acc=items.foldl g acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons i tail ih =>
    rw [List.foldl_cons,List.foldl_cons,agree i (by simp) acc]
    exact ih (fun j h s=>agree j (by simp [h]) s) _

theorem query_dot : wordDot 128 queryRow (fun _=>kUniform)=queryDotWord := by
  rw [show queryRow=queryLane from funext query_lane]
  let first : List (Fin 128) := (List.finRange 23).map (fun i=>⟨i.val,i.isLt.trans (by decide)⟩)
  let rest : List (Fin 128) := (List.finRange 105).map (fun i=>⟨i.val+23,by have hi:=i.isLt; omega⟩)
  have parts : List.finRange 128=first++rest := by decide +kernel
  let addLane := fun acc (j : Fin 128)=>FP.add .ieeeValue acc
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (queryLane j))
      (FP.cast .fp32 .ieeeValue kUniform))
  change (List.finRange 128).foldl addLane zero32=queryDotWord
  rw [parts,List.foldl_append]
  have active_lane (j : Fin 128) (mem : j∈first) (acc : FP.Value .fp32) :
      addLane acc j = FP.add .ieeeValue acc activeProduct := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    simp only [addLane,queryLane,Fin.val_mk,i.isLt,if_true]
    have same : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.ofBits .bf16 0x303d))
        (FP.cast .fp32 .ieeeValue kUniform)=activeProduct := by decide +kernel
    rw [same]
  have head : first.foldl addLane zero32=queryDotWord := by
    have equal := foldl_agrees first addLane (fun acc _=>FP.add .ieeeValue acc activeProduct)
      active_lane zero32
    rw [equal]
    have base : afterActive 0=zero32 := by decide +kernel
    rw [←base, active_fold first 0 (by decide)]
    decide +kernel
  rw [head]
  apply fold_fixed
  intro j mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have beyond : ¬i.val+23<23 := by omega
  simp only [addLane,queryLane,beyond,if_false]
  decide +kernel

#axiomsClean candidate_zero
#axiomsClean key_dot
#axiomsClean query_dot
end
end VeriTile.Triton.FP.BaddbmmMask.RegularUniform

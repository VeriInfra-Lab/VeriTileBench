import bench.bug_detection.tasks.moe__s16.Proofs.FP.GateSplit
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertValues
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm
  (profile tiny16 big16 singleWord sparse_dot gate_sparse activationValue activation_word half16)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 7200000

def expertGateWord (isUp : Bool) := if isUp then big16 else tiny16

def expertGateRegion (isUp : Bool) : RegionName := if isUp then "up" else "gate"

theorem columns_agree (isUp : Bool) (mem : RegionName→Nat→Cell Carrier) (expert : Nat)
    (inLane : Fin 2048) (outLane : Fin 640) :
    packedGateMatrix mem expert (inLane,packedColumn (if isUp then 1 else 0) outLane,PUnit.unit) =
      gateMatrix mem (expertGateRegion isUp) expert (inLane,outLane,PUnit.unit) := by
  cases isUp
  · exact packed_column_gate mem expert inLane outLane
  · exact packed_column_up mem expert inLane outLane

private theorem gate_column_sparse (mem : RegionName→Nat→Cell Carrier)
    (sample : SampleMemory mem) (isUp : Bool) (expert : Nat) (inLane : Fin 2048) (outLane : Fin 640) :
    gateMatrix mem (expertGateRegion isUp) expert (inLane,outLane,PUnit.unit) =
      value16 (singleWord (if expert=0 ∧ outLane.val=0 then expertGateWord isUp else zero16) inLane.val) := by
  cases isUp
  · exact gate_sparse mem "gate" tiny16 sample.gate expert inLane outLane
  · exact gate_sparse mem "up" big16 sample.up expert inLane outLane

private theorem dot_gate_word (isUp : Bool) (active : Bool) :
    FP.cast .bf16 .ieeeValue (wordDot 2048 (fun i => singleWord one16 i.val)
      (fun i => singleWord (if active then expertGateWord isUp else zero16) i.val)) =
        (if active then expertGateWord isUp else zero16) := by
  cases active
  · simp only [Bool.false_eq_true,if_false]
    rw [sparse_dot 2047 _ _ zero32 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · cases isUp
    · simp only [if_pos rfl,if_true,expertGateWord,Bool.false_eq_true,if_false]
      rw [sparse_dot 2047 _ _ (FP.cast .fp32 .ieeeValue tiny16) (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · simp only [if_pos rfl,if_true,expertGateWord]
      rw [sparse_dot 2047 _ _ (FP.cast .fp32 .ieeeValue big16) (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cast_word (rest : Algebra Carrier) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n])
    (i : TileIndex [m,n]) (word : FP.Value .fp32)
    (computed : dot16 rest a b i=value32 word) :
    castDot (profile rest) (dot16 rest) a b i=value16 (FP.cast .bf16 .ieeeValue word) := by
  have convert (value : FP.Value .fp32) :
      (profile rest).cast none .fp32 .bf16 (value32 value)=value16 (FP.cast .bf16 .ieeeValue value) := rfl
  exact (congrArg (fun v : Carrier=>(profile rest).cast none .fp32 .bf16 v) computed).trans (convert word)

theorem cast_gate_column (rest : Algebra Carrier) (tokens width expert : Nat) (isUp : Bool)
    (mem : RegionName→Nat→Cell Carrier) (sample : SampleMemory mem)
    (weights : Values Carrier .bf16 [2048,width]) (r : Fin tokens) (c : Fin width) (out : Fin 640)
    (column : ∀ j : Fin 2048, weights (j,c,PUnit.unit) =
      gateMatrix mem (expertGateRegion isUp) expert (j,out,PUnit.unit)) :
    castDot (profile rest) (dot16 rest) (xValues tokens mem) weights (r,c,PUnit.unit) =
      value16 (if expert=0 ∧ out.val=0 then expertGateWord isUp else zero16) := by
  let data := if expert=0 ∧ out.val=0 then expertGateWord isUp else zero16
  have raw := ordered_words rest (xValues tokens mem) weights r c
    (fun j => singleWord one16 j.val) (fun j => singleWord data j.val)
    (x_lane mem sample r) (fun j => (column j).trans (gate_column_sparse mem sample isUp expert j out))
  have result := cast_word rest (xValues tokens mem) weights (r,c,PUnit.unit) _ raw
  have value : FP.cast .bf16 .ieeeValue (wordDot 2048 (fun j=>singleWord one16 j.val)
      (fun j=>singleWord data j.val)) = data := by
    by_cases present : expert=0 ∧ out.val=0
    · simpa only [data,if_pos present,if_true] using dot_gate_word isUp Bool.true
    · simpa only [data,if_neg present,Bool.false_eq_true,if_false] using dot_gate_word isUp Bool.false
  exact result.trans (congrArg value16 value)

theorem gate_separate_word (rest : Algebra Carrier) (tokens expert : Nat) (isUp : Bool)
    (mem : RegionName→Nat→Cell Carrier) (sample : SampleMemory mem) (r : Fin tokens) (c : Fin 640) :
    castDot (profile rest) (dot16 rest) (xValues tokens mem) (gateMatrix mem (expertGateRegion isUp) expert)
      (r,c,PUnit.unit) = value16 (if expert=0 ∧ c.val=0 then expertGateWord isUp else zero16) :=
  cast_gate_column rest tokens 640 expert isUp mem sample _ r c c (fun _=>rfl)

theorem gate_combined_word (rest : Algebra Carrier) (tokens expert : Nat) (isUp : Bool)
    (mem : RegionName→Nat→Cell Carrier) (sample : SampleMemory mem) (r : Fin tokens) (c : Fin 640) :
    choosePart tokens (if isUp then 1 else 0)
      (castDot (profile rest) (dot16 rest) (xValues tokens mem) (packedGateMatrix mem expert)) (r,c,PUnit.unit) =
      value16 (if expert=0 ∧ c.val=0 then expertGateWord isUp else zero16) := by
  rw [selected_gate_word]
  exact cast_gate_column rest tokens 1280 expert isUp mem sample _ r _ c
    (fun j=>columns_agree isUp mem expert j c)

theorem both_activations_same (rest : Algebra Carrier) (expert : Nat) (col : Fin 640) :
    activationValue rest
      (value16 (if expert=0 ∧ col.val=0 then tiny16 else zero16))
      (value16 (if expert=0 ∧ col.val=0 then big16 else zero16)) =
    value16 (singleWord (if expert=0 then half16 else zero16) col.val) := by
  by_cases selected : expert=0 ∧ col.val=0
  · simpa [singleWord,selected,selected.1,selected.2] using activation_word rest Bool.true
  · have neither := activation_word rest Bool.false
    by_cases first : expert=0
    · have nonzero : col.val≠0 := fun z=>selected ⟨first,z⟩
      simpa [singleWord,selected,first,nonzero] using neither
    · simpa [singleWord,selected,first] using neither

#axiomsClean gate_separate_word
#axiomsClean gate_combined_word
#axiomsClean both_activations_same
end
end VeriTile.Triton.FP.MoEPacked

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SelectedWords
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000

def scaleWord : FP.Value .fp32 := FP.round .fp32 .ieeeValue (5/100 : Rat)
def selectionWord : FP.Value .fp32 := FP.round .fp32 .ieeeValue (3/10 : Rat)

def argmax (dtype : FloatDType) {shape : TileShape} (ax : Fin shape.length)
    (values : Values Word dtype.toTileDType shape) :
    Option (Values Word dtype.toTileDType (TileShape.eraseAxis shape ax) ×
      Values Word .nat (TileShape.eraseAxis shape ax)) :=
  if h : 0 < TileShape.axisDim shape ax then
    let i := fun out=>best h (fun k=>(toFloat dtype (values (TileShape.insertAxisIndex shape ax out k))).f32)
    some (fun out=>values (TileShape.insertAxisIndex shape ax out (i out)),fun out=>(i out).val)
  else none

def elementary (rest : Algebra Word) : Algebra Word :=
  {rest with
    literal := fun p d x=>
      if x=0.05 then store32 scaleWord
      else if x=0.3 then store32 selectionWord
      else if x=1 then store32 one32
      else rest.literal p d x
    unary := fun p op a=>
      match op with
      | .log => if a.f32=vocabSize then store32 logVocab else rest.unary p op a
      | .neg .fp32 | .neg .real => store32 a.f32.neg
      | _ => rest.unary p op a
    indexedMax := fun _ dtype {_} ax v=>argmax dtype ax v}

def model (rest : Algebra Word) : Algebra Word :=
  FA4MLA.model (elementary rest)

theorem sum_fp32 (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceSumTyped p .fp32 ax keep values =
      some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceSum ax keep values) := rfl

theorem sum_real (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceSumTyped p .real ax keep values =
      some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceSum ax keep values) := rfl

theorem max_fp32 (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceMaxTyped p .fp32 ax keep values =
      some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceMax ax keep values) := rfl

theorem max_real (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceMaxTyped p .real ax keep values =
      some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceMax ax keep values) := rfl

theorem indexed_max (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType)
    {shape : TileShape} (ax : Fin shape.length) (values : Values Word dtype.toTileDType shape) :
    (model rest).indexedMax p dtype ax values = argmax dtype ax values := rfl

theorem fp32_log_vocab (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).unary p .log (store32 vocabSize) = store32 logVocab := by
  change (if vocabSize=vocabSize then store32 logVocab else rest.unary p .log (store32 vocabSize)) = _
  rw [if_pos rfl]

theorem compare_lt (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType) :
    (model rest).compareLt p dtype=some (fun x y=>FP.lt .ieeeValue x.f32 y.f32) := rfl

#axiomsClean compare_lt
#axiomsClean sum_fp32
#axiomsClean sum_real
#axiomsClean max_fp32
#axiomsClean max_real
#axiomsClean indexed_max
#axiomsClean fp32_log_vocab
end
end VeriTile.Triton.FP.ChunkedLM

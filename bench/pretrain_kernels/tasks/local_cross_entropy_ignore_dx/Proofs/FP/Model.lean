import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def maxima (dtype : FloatDType) {shape : TileShape} (ax : Fin shape.length)
    (values : Values Carrier dtype.toTileDType shape) :
    Option (Values Carrier dtype.toTileDType (TileShape.eraseAxis shape ax) ×
      Values Carrier .nat (TileShape.eraseAxis shape ax)) :=
  if nonempty : 0<TileShape.axisDim shape ax then
    let i := fun out => VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.best nonempty
      (fun k => (toFloat dtype (values (TileShape.insertAxisIndex shape ax out k))).2)
    some (fun out => values (TileShape.insertAxisIndex shape ax out (i out)), fun out => (i out).val)
  else none

/-- IEEE ordered comparison for the floating input that selects ignored labels. -/
def keepComparison (a b : Carrier) : Bool :=
  FP.lt .ieeeValue a.2 b.2 || FP.eq .ieeeValue a.2 b.2

def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with
    literal := fun p d x => if d = .real ∧ x = 1/8 then value32 (FP.Value.ofBits .fp32 0x3e000000) else base.literal p d x
    compareLe := fun p d => if d = .real then some keepComparison else base.compareLe p d
    unary := fun p op a => match op with
      | .neg .real | .neg .fp32 => value32 a.2.neg
      | _ => base.unary p op a
    indexedMax := fun _ dtype {_} ax a => maxima dtype ax a}

theorem real_compare_supported (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).compareLe p .real = some keepComparison := rfl

theorem indexed_supported (rest : Algebra Carrier) (p : Option ComputeDType)
    (dtype : FloatDType) {shape : TileShape} (ax : Fin shape.length)
    (a : Values Carrier dtype.toTileDType shape) :
    (model rest).indexedMax p dtype ax a=maxima dtype ax a := rfl

#axiomsClean indexed_supported
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX

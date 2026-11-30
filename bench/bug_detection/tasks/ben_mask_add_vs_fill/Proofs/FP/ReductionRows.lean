import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem maximum_row (rest : Algebra Carrier) (p : Option ComputeDType) {rows cols : Nat}
    (a : Values Carrier .real [rows,cols]) (row : Fin rows) :
    (model rest).reduceMax p (shape:=[rows,cols]) 1 Bool.true a (row,(0 : Fin 1),PUnit.unit)=
      value32 ((List.finRange cols).foldl
        (fun acc k=>FP.MaximumExact.maximumValue acc (a (row,k,PUnit.unit)).2) inf32) := rfl

theorem sum_row (rest : Algebra Carrier) (p : Option ComputeDType) {rows cols : Nat}
    (a : Values Carrier .real [rows,cols]) (row : Fin rows) :
    (model rest).reduceSum p (shape:=[rows,cols]) 1 Bool.true a (row,(0 : Fin 1),PUnit.unit)=
      value32 ((List.finRange cols).foldl
        (fun acc k=>FP.add .ieeeValue acc (a (row,k,PUnit.unit)).2) zero32) := rfl
#axiomsClean maximum_row
#axiomsClean sum_row
end
end VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph

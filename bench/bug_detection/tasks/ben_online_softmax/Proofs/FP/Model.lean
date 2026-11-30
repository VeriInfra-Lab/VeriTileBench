import bench.bug_detection.tasks.ben_online_softmax.Proofs.FP.Words
import bench.bug_detection.tasks.ben_online_softmax.Proofs.FP.Source
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.OnlineSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def dot32 {m k n : Nat} (a : Values Carrier .real [m,k]) (b : Values Carrier .real [k,n]) :
    Values Carrier .real [m,n] :=
  fun (row,col,_)=>value32 ((List.finRange k).foldl
    (fun acc i=>FP.add .ieeeValue acc (FP.mul .ieeeValue (a (row,i,PUnit.unit)).2 (b (i,col,PUnit.unit)).2)) zero32)

def profile (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with dot := fun p {batch} {m k n} =>
    match batch with
    | [] => fun a b=>some (dot32 a b)
    | x::xs => base.dot p (batch:=x::xs) (m:=m) (k:=k) (n:=n)}

theorem dot32_available (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .real [m,k]) (b : Values Carrier .real [k,n]) :
    (profile rest).dot p (batch:=[]) a b=some (dot32 a b) := rfl

def dot16 (rest : Algebra Carrier) : Generic.DotOracle :=
  fun a b=>VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
      (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest)) .bf16 .bf16 [] a b

theorem dot16_available (rest : Algebra Carrier) : Generic.DotSupport (profile rest) (dot16 rest) := by
  intro p m k n a b
  exact dot_supported rest p a b

theorem read_written {α : Type} [Inhabited α] (dtype : TileDType) (a : FP.Structural.Value α dtype) :
    (Cell.mk dtype a).read dtype=a := by simp [Cell.read]

#axiomsClean dot32_available
#axiomsClean dot16_available
end
end VeriTile.Triton.FP.OnlineSoftmax

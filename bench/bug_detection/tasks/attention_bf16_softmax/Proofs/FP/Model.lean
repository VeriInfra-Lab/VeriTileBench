import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Certificates
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.Words
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

abbrev finiteProfile := VeriTile.Triton.FP.FiniteMaskAttention.model

def sumBF {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (a : Values Carrier .bf16 shape) : Values Carrier .bf16 (TileShape.reduceShape shape ax keep) :=
  fun i => value16 ((List.finRange (TileShape.axisDim shape ax)).foldl
    (fun acc j => FP.add .ieeeValue acc (a (reductionIndex ax keep i j)).1) zero16)

/-- Each explicit BF16 reduction step uses BF16 arithmetic. Both sources
use the same ordered FP32 dot and certified exponential on the inputs reached. -/
def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := finiteProfile rest
  {base with
    binary := fun p dtype op a b => match dtype,op with
      | .bf16,.sub => value16 (FP.sub .ieeeValue a.1 b.1)
      | _,_ => base.binary p dtype op a b
    unary := fun p op a => match op with
      | .exp => if a.2=lowScore then value32 lowExp else base.unary p op a
      | _ => base.unary p op a
    reduceSumTyped := fun p dtype {shape} ax keep =>
      match dtype with
      | .bf16 => fun a => some (sumBF ax keep a)
      | dtype => base.reduceSumTyped p dtype ax keep }

theorem sum_supported (rest : Algebra Carrier) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (a : Values Carrier .bf16 shape) :
    (model rest).reduceSumTyped p .bf16 ax keep a = some (sumBF ax keep a) := rfl

#axiomsClean sum_supported
end
end VeriTile.Triton.FP.BF16AttentionSoftmax

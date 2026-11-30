import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.GenericStages
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def scale (rest : Algebra Carrier) : Carrier :=
  (model rest).cast (some .fp32) .real .real
    ((model rest).binary (some .fp32) .real .pow ((model rest).literal (some .fp32) .real 128)
      ((model rest).literal (some .fp32) .real (-1/2)))

theorem scale_exact (rest : Algebra Carrier) : scale rest=value32 scaleWord := by
  norm_num [scale,model,base,VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  have word128 : (value32 (FP.Value.ofBits .fp32 0x43000000)).2.bits.toNat=0x43000000 := by decide +kernel
  have negativeHalf : (value32 (FP.Value.ofBits .fp32 0xbf000000)).2.bits.toNat=0xbf000000 := by decide +kernel
  simp only [word128,negativeHalf,not_true_eq_false,imp_false,not_false_eq_true,false_implies]

theorem literal_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0=value32 zero32 := by
  norm_num [model,base,VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word]
  intro impossible
  cases impossible

theorem cast_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .real .real a=a := rfl
theorem cast_narrow (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .real .bf16 a=value16 (FP.cast .bf16 .ieeeValue a.2) := rfl
theorem cast_dot (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .fp32 .bf16 a=value16 (FP.cast .bf16 .ieeeValue a.2) := rfl
theorem cast_widen (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .bf16 .real a=value32 (FP.cast .fp32 .ieeeValue a.1) := rfl
theorem add_value (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .real .add a b=value32 (FP.add .ieeeValue a.2 b.2) := rfl
theorem mul_value (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .real .mul a b=value32 (FP.mul .ieeeValue a.2 b.2) := rfl
theorem sub_value (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .real .sub a b=value32 (FP.sub .ieeeValue a.2 b.2) := rfl
theorem div_value (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .real .div a b=value32 (FP.div .ieeeValue a.2 b.2) := rfl
theorem exp_value (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).unary p .exp a=value32 (FP.ExponentialExact.tlExp (expResidual rest) a.2) := rfl
#axiomsClean scale_exact
#axiomsClean literal_zero
#axiomsClean cast_real
#axiomsClean cast_narrow
#axiomsClean cast_dot
#axiomsClean cast_widen
#axiomsClean add_value
#axiomsClean mul_value
#axiomsClean sub_value
#axiomsClean div_value
#axiomsClean exp_value
end
end VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph

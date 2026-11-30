import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution13

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2200

private theorem literalOne (rest : Algebra Carrier) :
    (profile (witnessRest rest)).literal (some .fp32) .real 1.0=value32 one32 := by
  norm_num [profile,model,base,VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word,
    show FloatDType.real≠.bf16 by decide]

theorem scalarCellCandidate12 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .fp32)
    (atA : (s.mem "candidate_vmul_4" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 a) :
    (execCandidate12 (witnessRest rest) n s).val.mem "candidate_vto_copy_4" i.val=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue a)) := by
  simp only [execCandidate12]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_4" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA]

  all_goals rfl

#axiomsClean scalarCellCandidate12

theorem scalarCellCandidate13 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .fp32) (b : FP.Value .fp32) (sigma : FP.Value .fp32)
    (atA : (s.mem "candidate_vmul_5" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 a) (atB : (s.mem "candidate_vto_copy" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 b) (sigmoid : ∀ p : Option ComputeDType, (profile (witnessRest rest)).unary p .sigmoid (value32 b)=value32 sigma) :
    (execCandidate13 (witnessRest rest) n s).val.mem "candidate_vsilu_backward" i.val=Cell.mk .real (value32 (FP.mul .ieeeValue (FP.mul .ieeeValue a sigma) (FP.add .ieeeValue one32 (FP.mul .ieeeValue b (FP.sub .ieeeValue one32 sigma))))) := by
  simp only [execCandidate13]
  rw [PointwiseScratch.dense_at n "candidate_vsilu_backward" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA ,atB ,sigmoid]
  rw [literalOne rest]
  all_goals rfl

#axiomsClean scalarCellCandidate13

theorem scalarCellCandidate14 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .fp32)
    (atA : (s.mem "candidate_vsilu_backward" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 a) :
    (execCandidate14 (witnessRest rest) n s).val.mem "candidate_vto_copy_5" i.val=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue a)) := by
  simp only [execCandidate14]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_5" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA]

  all_goals rfl

#axiomsClean scalarCellCandidate14

end
end VeriTile.Triton.FP.MLPBackwardDX

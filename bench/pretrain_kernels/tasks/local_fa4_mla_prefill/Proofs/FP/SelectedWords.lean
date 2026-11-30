import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel

namespace VeriTile.Triton.FP.FA4MLA
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus64)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same cast_widen)
noncomputable section

theorem copy16 (rest : Algebra Word) (p : Option ComputeDType) (x : Word) :
    (model rest).cast p .bf16 .bf16 x = x :=
  cast_same (arithmetic rest) p .bf16 x

theorem copy32 (rest : Algebra Word) (p : Option ComputeDType) (x : Word) :
    (model rest).cast p .real .fp32 x = x := rfl

theorem widen16 (rest : Algebra Word) (p : Option ComputeDType) (x : FP.Value .bf16) :
    (model rest).cast p .bf16 .real (store16 x) = store32 (FP.cast .fp32 .ieeeValue x) := rfl

theorem narrow32 (rest : Algebra Word) (p : Option ComputeDType) (x : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (store32 x) = store16 (FP.cast .bf16 .ieeeValue x) := by
  simp [model,arithmetic,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,store32]
  intro impossible
  exact False.elim ((show (0#64 : BitVec 64) ≠ minus64 by decide +kernel) impossible)

theorem mask_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real (-338953138925153547590470800371487866880.0)=store32 mask32 := by
  have notZero : (-338953138925153547590470800371487866880.0 : ℝ) ≠ 0 := by norm_num
  simp [model,arithmetic,elementary,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,notZero]

theorem scale_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.041666666666666664=store32 scale32 := by
  have notZero : (0.041666666666666664 : ℝ) ≠ 0 := by norm_num
  have different : (0.041666666666666664 : ℝ) ≠ -338953138925153547590470800371487866880.0 := by norm_num
  simp [model,arithmetic,elementary,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,notZero,different]

theorem zero_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0=store32 zero32 := by
  simp [model,arithmetic,elementary,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,zero32]

#axiomsClean copy16
#axiomsClean copy32
#axiomsClean widen16
#axiomsClean narrow32
#axiomsClean mask_literal
#axiomsClean scale_literal
#axiomsClean zero_literal
end
end VeriTile.Triton.FP.FA4MLA

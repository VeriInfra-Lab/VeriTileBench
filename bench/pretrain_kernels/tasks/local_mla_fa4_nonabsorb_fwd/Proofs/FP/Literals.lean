import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity positiveInf16 negativeInfinity nan32 mask32 mask16)
noncomputable section

def bf (v : FP.Value .bf16) : Cell Word := Cell.mk .bf16 (store16 v)
def fp (v : FP.Value .fp32) : Cell Word := Cell.mk .real (store32 v)
def predicate (v : Bool) : Cell Word := Cell.mk .bool v
def signed (v : Int) : Cell Word := Cell.mk .int v

def MemoryAs (s : State Word) (r : RegionName) (n : Nat) (v : Nat → Cell Word) : Prop :=
  ∀ i, i<n → s.mem r i=v i

theorem read_bf (v : FP.Value .bf16) : (bf v).read .bf16=store16 v := rfl
theorem read_fp (v : FP.Value .fp32) : (fp v).read .real=store32 v := rfl
theorem read_predicate (v : Bool) : (predicate v).read .bool=v := rfl
theorem read_signed (v : Int) : (signed v).read .int=v := rfl

theorem mapped_literals (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.04419417382415922=store32 projectionScale ∧
    (model rest).literal p .real 0.1=store32 gammaScale ∧
    (model rest).literal p .real 1.0=store32 one32 ∧
    (model rest).literal p .real 0.0625=store32 inverse16 ∧
    (model rest).literal p .real 0.03125=store32 (FP.Value.ofBits .fp32 0x3d000000) ∧
    (model rest).literal p .real 256.0=store32 square32 ∧
    (model rest).literal p .real 0.000001=store32 normEpsilon ∧
    (model rest).literal p .real 0.07216878364870322=store32 scoreScale ∧
    (model rest).literal p .real (-338953138925153547590470800371487866880.0)=store32 mask32 ∧
    (model rest).literal p .real 0.0=store32 zero32 := by
  simp [model,arithmetic,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic,FA4MLA.elementary,elementary,literals,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,zero32]
  norm_num

theorem strict_zero :
    FP.mul .ieeeValue zero32 projectionScale=zero32 ∧
    FP.mul .ieeeValue zero32 gammaScale=zero32 ∧
    FP.mul .ieeeValue zero32 inverse16=zero32 ∧
    FP.mul .ieeeValue zero32 (FP.Value.ofBits .fp32 0x3d000000)=zero32 ∧
    FP.add .ieeeValue zero32 one32=one32 ∧
    FP.mul .ieeeValue one32 one32=one32 ∧
    FP.cast .bf16 .ieeeValue zero32=plus16 ∧
    FP.add .ieeeValue plus16 plus16=plus16 ∧
    FP.sub .ieeeValue plus16 plus16=plus16 ∧
    FP.mul .ieeeValue plus16 one16=plus16 ∧ FP.mul .ieeeValue plus16 plus16=plus16 := by
  decide +kernel

#axiomsClean mapped_literals
#axiomsClean strict_zero
end
end VeriTile.Triton.FP.NonAbsorbWideScore

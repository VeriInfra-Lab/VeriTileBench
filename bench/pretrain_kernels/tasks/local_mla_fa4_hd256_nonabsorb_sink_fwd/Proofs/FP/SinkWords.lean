import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation

open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionModel projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2200

private def half : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f000000

/-- Provide the additional FP32 literal used by the original and candidate
sink preparation, with its exact bit encoding. -/
def literalRest (rest : Algebra Word) : Algebra Word :=
  { rest with literal := fun p d x => if x = 0.5 then store32 half else rest.literal p d x }

abbrev model (rest : Algebra Word) : Algebra Word := projectionModel (witnessRest (literalRest rest))

private theorem literal_half (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.5 = store32 half := by
  norm_num [model, projectionModel, projectionRest, literalRest, witnessRest,
    NonAbsorbWideScore.model, NonAbsorbWideScore.arithmetic, NonAbsorbWideScore.elementary,
    NonAbsorbWideScore.literals, VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic, FA4MLA.elementary, PermuteProbabilityPair.model, PermutePair.profile]

private theorem negative_infinity_times_half : FP.mul .ieeeValue negativeInfinity half = negativeInfinity := by decide +kernel

private theorem narrow_negative_infinity : FP.cast .bf16 .ieeeValue negativeInfinity = (FP.Value.infinity .bf16 Bool.true) := by decide +kernel

theorem scaled_sink (rest : Algebra Word) (width : Nat) (scratch : RegionName) (s : State Word)
    (i : Nat) (inside : i < width)
    (input : s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    (runScale (model rest) width scratch s).val.mem scratch i = Cell.mk .real (store32 negativeInfinity) := by
  simp only [runScale]
  rw [PointwiseScratch.dense_at width scratch _ _ i inside]
  dsimp only
  rw [input, literal_half]
  change Cell.mk .real (store32 (FP.mul .ieeeValue negativeInfinity half)) = _
  rw [negative_infinity_times_half]

theorem prepared_sink (rest : Algebra Word) (width : Nat) (scratch output : RegionName)
    (s : State Word) (i : Nat) (inside : i < width)
    (input : s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    (runNarrow (model rest) width scratch output (runScale (model rest) width scratch s).val).val.mem output i =
      Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true)) := by
  have scaled := scaled_sink rest width scratch s i inside input
  simp only [runNarrow]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  dsimp only
  rw [scaled]
  change Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue negativeInfinity)) = _
  rw [narrow_negative_infinity]

#axiomsClean literal_half
#axiomsClean scaled_sink
#axiomsClean prepared_sink

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation

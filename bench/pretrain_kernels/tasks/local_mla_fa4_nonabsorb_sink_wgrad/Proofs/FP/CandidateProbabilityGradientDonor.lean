import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.WeightProbabilityGradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientDots (Half)
open CandidateGradientStages (Stage evaluate registered layout)
open CandidateGradientReadback (Zero16 Zero32)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev bounds := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev slice (start count : Nat) := (surface.drop start).take count
private abbrev dot (half : Half) := slice half.start 4

/-- The gradient launches consume the later sequence first. -/
def probabilityRegion (half : Half) := (layout half .differentiate).right

private theorem padding_layout (half : Half) :
    dot half ++ (registered half .widen ++ registered half .pad) = slice half.start 14 := by cases half <;> rfl

private theorem probability_frame (half : Half) :
    (slice half.start 14).all (avoids (probabilityRegion half)) = Bool.true := by
  cases half <;> decide +kernel

private abbrev stageState (rest : Algebra Word) (half : Half) (stage : Stage) (s : State Word) :=
  (evaluate rest (layout half stage).rows half stage s).val

attribute [local irreducible] Kernels.candidate evaluate in
private theorem padded (rest : Algebra Word) (half : Half) (s : State Word)
    (gradient : Zero16 s "candidate_vmm_4" 262144) (values : Zero16 s "candidate_vbmm_1" 262144) :
    ∃ t, Trace (model rest) bounds (slice half.start 14) s t ∧
      Zero32 t (layout half .differentiate).left 132096 := by
  obtain ⟨a, dotRun, known⟩ := CandidateGradientDots.execute
    (projectionRest (witnessRest (literalRest rest))) half s gradient values
  have dots : Trace (model rest) bounds (dot half) s a := dotRun
  have left : Zero16 a (layout half .widen).left 131072 := by cases half <;> exact known
  let b := stageState rest half .widen a
  have widened : Zero32 b (layout half .pad).left 131072 := by
    have result := CandidateGradientReadback.widen rest (layout half .widen).rows half a left
    cases half <;> exact result
  let c := stageState rest half .pad b
  have pad : Zero32 c (layout half .differentiate).left 132096 := by
    have result := CandidateGradientReadback.pad rest (layout half .pad).rows half b widened
    cases half <;> exact result
  exact ⟨c, pin (dots.concat ((CandidateGradientStages.execute rest half .widen a).concat
    (CandidateGradientStages.execute rest half .pad b))) (padding_layout half), pad⟩


def derivativeRegion (half : Half) := (layout half .differentiate).output

private theorem layout_exact (half : Half) :
    slice half.start 14 ++ registered half .differentiate = slice half.start 24 := by cases half <;> rfl

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (gradient : Zero16 s "candidate_vmm_4" 262144)
    (values : Zero16 s "candidate_vbmm_1" 262144)
    (p : MemoryAs s (probabilityRegion half) 132096 probabilityCell) :
    ∃ t, Trace (model rest) bounds (slice half.start 24) s t ∧
      Zero32 t (derivativeRegion half) 132096 := by
  obtain ⟨a, initial, input⟩ := padded rest half s gradient values
  have prob : MemoryAs a (probabilityRegion half) 132096 probabilityCell := fun i live =>
    (preserved (model rest) (probabilityRegion half) i _ (probability_frame half) s a initial.ran).trans (p i live)
  let t := stageState rest half .differentiate a
  have found : Zero32 t (derivativeRegion half) 132096 := by
    have words := CandidateGradientReadback.differentiate rest
      (layout half .differentiate).rows half a input prob
    cases half <;> exact words
  exact ⟨t, pin (initial.concat (CandidateGradientStages.execute rest half .differentiate a)) (layout_exact half), found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.WeightProbabilityGradient

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradient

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
open local_mla_fa4_nonabsorb_sink_dsink
open CandidateGradientStages (Stage evaluate)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open CandidateGradientReadback (Zero16 Zero32)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev bounds := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev slice (start count : Nat) := (surface.drop start).take count
private abbrev dot (half : Half) := slice half.start 4

private def donorHalf : Half → local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientDots.Half
  | .later => .later
  | .earlier => .earlier

private abbrev layout (half : Half) (stage : Stage) := CandidateGradientStages.layout (donorHalf half) stage
private abbrev registered (half : Half) (stage : Stage) := slice (layout half stage).offset (layout half stage).count
private abbrev originalBounds := local_mla_fa4_nonabsorb_sink_dsink.WitnessInput.bounds

private def ports : List RegionName :=
  ["candidate_vbmm_6", "candidate_vbmm_7", "candidate_vto_copy_31", "candidate_vto_copy_32",
    "candidate_vto_copy_33", "candidate_vto_copy_34", "candidate_vslice_backward",
    "candidate_vslice_backward_1", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsoftmax_backward_data",
    "candidate_vsoftmax_backward_data_1", "candidate_vsum_1", "candidate_vsum_2"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : originalBounds r = bounds r := by
  have checked : ports.all (fun p => decide (originalBounds p = bounds p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem binding (half : Half) (stage : Stage) :
    CandidateGradientStages.registered (donorHalf half) stage = registered half stage := by
  cases half <;> cases stage <;> rfl

private theorem transfer (M : Algebra Word) (half : Half) (stage : Stage) :
    Transfers M originalBounds bounds (CandidateGradientStages.registered (donorHalf half) stage) := by
  cases half <;> cases stage <;> prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate evaluate in
private theorem stage_run (rest : Algebra Word) (half : Half) (stage : Stage) (s : State Word) :
    Trace (model rest) bounds (registered half stage) s
      (evaluate rest (layout half stage).rows (donorHalf half) stage s).val := by
  have original := CandidateGradientStages.execute rest (donorHalf half) stage s
  exact pin ⟨original.ran, trace _ _ _ _ (transfer _ half stage) s original.safe⟩ (binding half stage)

/-- The gradient launches consume the later sequence first. -/
def probabilityRegion (half : Half) := (layout half .differentiate).right

def outputRegion (half : Half) := (layout half .narrow).output

private theorem padding_layout (half : Half) :
    dot half ++ (registered half .widen ++ registered half .pad) = slice half.start 14 := by cases half <;> rfl

private theorem reduction_layout (half : Half) :
    registered half .differentiate ++ (registered half .sum ++ registered half .narrow) =
      slice (half.start + 14) 21 := by cases half <;> rfl

private theorem block_layout (half : Half) :
    slice half.start 14 ++ slice (half.start + 14) 21 = slice half.start 35 := by cases half <;> rfl

private theorem probability_frame (half : Half) :
    (slice half.start 14).all (avoids (probabilityRegion half)) = Bool.true := by
  cases half <;> decide +kernel

private abbrev stageState (rest : Algebra Word) (half : Half) (stage : Stage) (s : State Word) :=
  (evaluate rest (layout half stage).rows (donorHalf half) stage s).val

attribute [local irreducible] Kernels.candidate evaluate in
private theorem padded (rest : Algebra Word) (half : Half) (s : State Word)
    (gradient : Zero16 s "candidate_vmm_4" 524288) (values : Zero16 s "candidate_vbmm_1" 524288) :
    ∃ t, Trace (model rest) bounds (slice half.start 14) s t ∧
      Zero32 t (layout half .differentiate).left 132096 := by
  obtain ⟨a, dotRun, known⟩ := CandidateGradientDots.execute
    (projectionRest (witnessRest (literalRest rest))) half s gradient values
  have dots : Trace (model rest) bounds (dot half) s a := dotRun
  have left : Zero16 a (layout half .widen).left 131072 := by cases half <;> exact known
  let b := stageState rest half .widen a
  have widened : Zero32 b (layout half .pad).left 131072 := by
    have result := CandidateGradientReadback.widen rest (layout half .widen).rows (donorHalf half) a left
    cases half <;> exact result
  let c := stageState rest half .pad b
  have pad : Zero32 c (layout half .differentiate).left 132096 := by
    have result := CandidateGradientReadback.pad rest (layout half .pad).rows (donorHalf half) b widened
    cases half <;> exact result
  exact ⟨c, pin (dots.concat ((stage_run rest half .widen a).concat
    (stage_run rest half .pad b))) (padding_layout half), pad⟩

attribute [local irreducible] Kernels.candidate evaluate in
private theorem reduce (rest : Algebra Word) (half : Half) (s : State Word)
    (g : Zero32 s (layout half .differentiate).left 132096)
    (p : MemoryAs s (probabilityRegion half) 132096 probabilityCell) :
    ∃ t, Trace (model rest) bounds (slice (half.start + 14) 21) s t ∧ Zero16 t (outputRegion half) 8 := by
  let a := stageState rest half .differentiate s
  have d : Zero32 a (layout half .sum).left 132096 := by
    have result := CandidateGradientReadback.differentiate rest (layout half .differentiate).rows (donorHalf half) s g p
    cases half <;> exact result
  let b := stageState rest half .sum a
  have sum : Zero32 b (layout half .narrow).left 8 := by
    have result := CandidateGradientReadback.sum rest (layout half .sum).rows (donorHalf half) a (by cases half <;> decide) d
    cases half <;> exact result
  let t := stageState rest half .narrow b
  have output : Zero16 t (outputRegion half) 8 := by
    have result := CandidateGradientReadback.narrow rest (layout half .narrow).rows (donorHalf half) b (by cases half <;> decide) sum
    cases half <;> exact result
  have ran := (stage_run rest half .differentiate s).concat
    ((stage_run rest half .sum a).concat (stage_run rest half .narrow b))
  exact ⟨t, pin ran (reduction_layout half), output⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (gradient : Zero16 s "candidate_vmm_4" 524288) (values : Zero16 s "candidate_vbmm_1" 524288)
    (p : MemoryAs s (probabilityRegion half) 132096 probabilityCell) :
    ∃ t, Trace (model rest) bounds (slice half.start 35) s t ∧ Zero16 t (outputRegion half) 8 := by
  obtain ⟨a, first, paddedWords⟩ := padded rest half s gradient values
  have probabilities : MemoryAs a (probabilityRegion half) 132096 probabilityCell := fun i live =>
    (preserved (model rest) (probabilityRegion half) i _ (probability_frame half) s a first.ran).trans (p i live)
  obtain ⟨t, last, result⟩ := reduce rest half a paddedWords probabilities
  exact ⟨t, pin (first.concat last) (block_layout half), result⟩

#axiomsClean padded
#axiomsClean reduce
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradient

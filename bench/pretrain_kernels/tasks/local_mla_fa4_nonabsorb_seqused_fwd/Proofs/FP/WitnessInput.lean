import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (linear_cell queryProjection queryHeads tokens)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.WitnessInput (keyProjection keyHeads)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 20000000

abbrev io := IO.FP.io Word

/-- Eight parameter and token channels for the three 96-token sequences. -/
abbrev sample : State Word :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.WitnessInput.sample

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 ScoreWitness.keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun j => store16 (tokens j.1.val)) (fun i => Fin.elim0 i))))))))

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : io.InputCells inputs sample := by
  intro i j _
  fin_cases i <;> try rfl
  · change TileIndex [131072] at j
    change Cell.mk .real (store32 (queryProjection (TileShape.linearIndex [131072] j))) =
      Cell.mk .real (store32 (queryProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [393216] at j
    change Cell.mk .real (store32 (queryHeads (TileShape.linearIndex [393216] j))) =
      Cell.mk .real (store32 (queryHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [294912] at j
    change Cell.mk .real (store32 (keyProjection (TileShape.linearIndex [294912] j))) =
      Cell.mk .real (store32 (keyProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [1048576] at j
    change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [1048576] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [147456] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [147456] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

abbrev bounds := BufferBounds.bounds

private theorem bounded_channel (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_cell]
  exact j.1.isLt

private theorem scratch_shapes :
    io.scratch.all (fun c => decide (c.shape = [bounds c.buf])) = Bool.true := by
  decide +kernel

theorem bounded : io.InBounds bounds inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r missing
    exact if_neg missing
  · intro i j _
    fin_cases i
    all_goals exact bounded_channel _ (by decide +kernel) j
  · intro o j _
    fin_cases o
    exact bounded_channel _ (by decide +kernel) j
  · intro k j _
    let c := io.scratch[k]
    have member : c ∈ io.scratch := List.getElem_mem k.isLt
    exact bounded_channel c (of_decide_eq_true (List.all_eq_true.mp scratch_shapes c member)) j


theorem parameters (job : Invocation Word) :
    local_mla_fa4_absorb_fwd.ProjectionPrelude.Inputs (job.initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

theorem tokens_all (job : Invocation Word) :
    FP.NonAbsorbWideScore.MemoryAs (job.initial sample) "input0" 147456
      (fun i => FP.NonAbsorbWideScore.bf (tokens i)) := by
  intro i _
  rw [Invocation.initial_mem]
  rfl

#axiomsClean parameters
#axiomsClean tokens_all
#axiomsClean bounded_channel
#axiomsClean scratch_shapes
#axiomsClean admitted
#axiomsClean typed
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.WitnessInput

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_fwd.WitnessInput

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

/-- The smaller input uses the same coefficient values and token pattern. -/
abbrev positions := local_mla_fa4_te_rope_cp_absorb_dx.FPWitness.fixedPositions

private abbrev baseSample : State Word :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.WitnessInput.sample

def sample : State Word :=
  { baseSample with mem := fun r i =>
    if r = "constantee33028f0f" then Cell.mk .int (positions.getD i 0) else baseSample.mem r i }


def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 ScoreWitness.keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun j => store16 (tokens j.1.val))
                  (Fin.cases (fun j => positions.getD j.1.val 0) (fun i => Fin.elim0 i)))))))))

theorem admitted : IO.FP.admissible inputs := by intro j; rfl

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
  · change TileIndex [65536] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [65536] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]
  · change Cell.mk .int (positions.getD (TileShape.linearIndex [128] j) 0) =
      Cell.mk .int (positions.getD j.1.val 0)
    rw [linear_cell]

abbrev bounds := BufferBounds.bounds

private theorem bounded_channel (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_cell]
  exact j.1.isLt

private def scratchShape (c : IOChannel) : Bool :=
  decide (c.shape = [bounds c.buf])

private theorem scratch_append (n : Nat)
    (part : ((io.scratch.drop n).take 32).all scratchShape = Bool.true)
    (rest : (io.scratch.drop (n + 32)).all scratchShape = Bool.true) :
    (io.scratch.drop n).all scratchShape = Bool.true := by
  have next : ((io.scratch.drop n).drop 32).all scratchShape = Bool.true := by
    rw [List.drop_drop]
    exact rest
  rw [← List.take_append_drop 32 (io.scratch.drop n), List.all_append, part, next]
  rfl

private theorem scratch_0 :
    ((io.scratch.drop 0).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_32 :
    ((io.scratch.drop 32).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_64 :
    ((io.scratch.drop 64).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_96 :
    ((io.scratch.drop 96).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_128 :
    ((io.scratch.drop 128).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_160 :
    ((io.scratch.drop 160).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_192 :
    ((io.scratch.drop 192).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_224 :
    ((io.scratch.drop 224).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_256 :
    ((io.scratch.drop 256).take 32).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_shapes : io.scratch.all scratchShape = Bool.true := by
  change (io.scratch.drop 0).all scratchShape = Bool.true
  refine scratch_append 0 scratch_0 ?_
  change (io.scratch.drop 32).all scratchShape = Bool.true
  refine scratch_append 32 scratch_32 ?_
  change (io.scratch.drop 64).all scratchShape = Bool.true
  refine scratch_append 64 scratch_64 ?_
  change (io.scratch.drop 96).all scratchShape = Bool.true
  refine scratch_append 96 scratch_96 ?_
  change (io.scratch.drop 128).all scratchShape = Bool.true
  refine scratch_append 128 scratch_128 ?_
  change (io.scratch.drop 160).all scratchShape = Bool.true
  refine scratch_append 160 scratch_160 ?_
  change (io.scratch.drop 192).all scratchShape = Bool.true
  refine scratch_append 192 scratch_192 ?_
  change (io.scratch.drop 224).all scratchShape = Bool.true
  refine scratch_append 224 scratch_224 ?_
  change (io.scratch.drop 256).all scratchShape = Bool.true
  refine scratch_append 256 scratch_256 ?_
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

#axiomsClean bounded_channel
#axiomsClean scratch_shapes
#axiomsClean admitted
#axiomsClean typed
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_fwd.WitnessInput

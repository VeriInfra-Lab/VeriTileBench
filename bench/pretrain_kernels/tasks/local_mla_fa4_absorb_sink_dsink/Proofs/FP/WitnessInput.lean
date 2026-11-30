import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ExactPortBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp linear_cell queryProjection queryHeads tokens)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

private abbrev keyProjection :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput.keyProjection
private abbrev keyGain :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness.keyGammaParameter
private abbrev keyHeads :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput.keyHeads

/-- The near-overflow attention scores use the absorb-forward input. The sink is
negative infinity and the upstream BF16 gradient is positive zero. -/
def cells (region : RegionName) (i : Nat) : Cell Word :=
  if region = "parameter7" then fp negativeInfinity
  else if region = "input1" then bf plus16
  else VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput.cells region i

def sample : State Word :=
  { VeriTile.Triton.FP.PermutePair.sample with mem := cells }

abbrev io := IO.FP.io Word

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 keyGain)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun _ => store32 negativeInfinity)
                  (Fin.cases (fun j => store16 (tokens j.1.val))
                    (Fin.cases (fun _ => store16 plus16) (fun i => Fin.elim0 i))))))))))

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
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

#axiomsClean typed

theorem projection_inputs :
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.Inputs sample :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem sink : MemoryAs sample "parameter7" 8 (fun _ => fp negativeInfinity) := fun _ _ => rfl

theorem gradient : MemoryAs sample "input1" 131072 (fun _ => bf plus16) := fun _ _ => rfl

#axiomsClean projection_inputs
#axiomsClean sink
#axiomsClean gradient

abbrev bounds := BufferBounds.bounds

private theorem declared :
    (ExactPortBounds.capacities io).map Prod.fst = io.buffers := by
  decide +kernel

private theorem distinct : io.buffers.Nodup := by
  decide +kernel

private theorem flat (channel : IOChannel) (member : channel ∈ ExactPortBounds.channels io) :
    channel.shape.length = 1 := by
  have checked : (ExactPortBounds.channels io).all (fun p => decide (p.shape.length = 1)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked channel member)

theorem bounded : io.InBounds bounds inputs :=
  ExactPortBounds.linear io inputs declared distinct flat (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

#axiomsClean declared
#axiomsClean distinct
#axiomsClean flat
#axiomsClean admitted
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput

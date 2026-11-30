import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.IO

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.HD256NonAbsorbScore
  (witnessCells queryProjection queryHeads keyProjection keyHeads tokens linear_cell)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 14000000

/-- Retain the source-bound query/key inputs and give the additional sink
parameter FP32 negative infinity. It contributes a masked lane to softmax. -/
def cells (region : RegionName) (offset : Nat) : Cell Word :=
  if region = "parameter7" then Cell.mk .real (store32 negativeInfinity) else witnessCells region offset

def sample : State Word :=
  { VeriTile.Triton.FP.HD256NonAbsorbScore.sample with mem := cells }

def inputs : (IO.FP.io Word).Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 zero32)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun _ => store32 negativeInfinity)
                  (Fin.cases (fun j => store16 (tokens j.1.val)) (fun i => Fin.elim0 i)))))))))

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : (IO.FP.io Word).InputCells inputs sample := by
  intro i j _
  fin_cases i <;> try rfl
  · change TileIndex [131072] at j
    change Cell.mk .real (store32 (queryProjection (TileShape.linearIndex [131072] j))) =
      Cell.mk .real (store32 (queryProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [524288] at j
    change Cell.mk .real (store32 (queryHeads (TileShape.linearIndex [524288] j))) =
      Cell.mk .real (store32 (queryHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [163840] at j
    change Cell.mk .real (store32 (keyProjection (TileShape.linearIndex [163840] j))) =
      Cell.mk .real (store32 (keyProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [917504] at j
    change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [917504] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

theorem sink_cells (i : Nat) : sample.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity) := rfl

#axiomsClean admitted
#axiomsClean typed
#axiomsClean sink_cells

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput

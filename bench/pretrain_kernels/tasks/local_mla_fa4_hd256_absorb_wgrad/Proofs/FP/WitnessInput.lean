import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.HD256NonAbsorbScore (queryProjection queryHeads tokens linear_cell)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyGammaParameter)
open local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput (keyProjection keyHeads)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

abbrev io := IO.FP.io Word

abbrev sample := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.sample

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun j => store16 (tokens j.1.val))
                  (Fin.cases (fun _ => store16 plus16) (fun i => Fin.elim0 i)))))))))

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : io.InputCells inputs sample := by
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
  · change TileIndex [294912] at j
    change Cell.mk .real (store32 (keyProjection (TileShape.linearIndex [294912] j))) =
      Cell.mk .real (store32 (keyProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [1835008] at j
    change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [1835008] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

theorem gradient : MemoryAs sample "input1" 131072 (fun _ => bf plus16) :=
  local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.gradient

abbrev bounds := ExactPortBounds.bounds io

private theorem declared : (ExactPortBounds.capacities io).map Prod.fst = io.buffers := by
  decide +kernel

private theorem distinct : io.buffers.Nodup := by decide +kernel

private theorem flat (c : IOChannel) (member : c ∈ ExactPortBounds.channels io) : c.shape.length = 1 := by
  have checked : (ExactPortBounds.channels io).all (fun p => decide (p.shape.length = 1)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked c member)

theorem bounded : io.InBounds bounds inputs :=
  ExactPortBounds.linear io inputs declared distinct flat
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

#axiomsClean admitted
#axiomsClean typed
#axiomsClean gradient
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.WitnessInput

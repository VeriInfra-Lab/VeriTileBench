import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp queryProjection queryHeads tokens linear_cell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput (keyProjection keyHeads)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def cells (name : RegionName) (i : Nat) : Cell Word :=
  if name = "input1" then bf plus16
  else VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput.cells name i

def sample : State Word :=
  { VeriTile.Triton.FP.PermutePair.sample with mem := cells }

abbrev io := IO.FP.io Word

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 ScoreWitness.keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun j => store16 (tokens j.1.val))
                (Fin.cases (fun _ => store16 plus16) (fun i => Fin.elim0 i))))))))

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : io.InputCells inputs sample := by
  intro i j _
  fin_cases i <;> try rfl
  · change Cell.mk .real (store32 (queryProjection (TileShape.linearIndex [131072] j))) =
      Cell.mk .real (store32 (queryProjection j.1.val))
    rw [linear_cell]
  · change Cell.mk .real (store32 (queryHeads (TileShape.linearIndex [393216] j))) =
      Cell.mk .real (store32 (queryHeads j.1.val))
    rw [linear_cell]
  · change Cell.mk .real (store32 (keyProjection (TileShape.linearIndex [294912] j))) =
      Cell.mk .real (store32 (keyProjection j.1.val))
    rw [linear_cell]
  · change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [1048576] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

private def sizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun channel => (channel.buf, channel.shape.headD 0)

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (sizes.lookup r).getD 0 else 0

private theorem channel_bounded (channel : IOChannel) (shape : channel.shape = [bounds channel.buf]) :
    ∀ index : TileIndex channel.shape, TileShape.linearIndex channel.shape index < bounds channel.buf := by
  rw [shape]
  intro index
  rw [linear_cell]
  exact index.1.isLt

private theorem scratch_shapes :
    io.scratch.all (fun channel => decide (channel.shape = [bounds channel.buf])) = Bool.true := by
  decide +kernel

theorem bounded : io.InBounds bounds inputs := by
  refine ⟨fun r missing => if_neg missing, ?_, ?_, ?_⟩
  · intro i index _
    fin_cases i
    all_goals exact channel_bounded _ (by decide +kernel) index
  · intro o index _
    fin_cases o
    exact channel_bounded _ (by decide +kernel) index
  · intro k index _
    let channel := io.scratch[k]
    have member : channel ∈ io.scratch := List.getElem_mem k.isLt
    have shape := of_decide_eq_true (List.all_eq_true.mp scratch_shapes channel member)
    exact channel_bounded channel shape index

#axiomsClean typed
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.WitnessInput

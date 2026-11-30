import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp queryProjection tokens linear_cell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
noncomputable section

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

abbrev io := IO.FP.io Word

def queryHeads (i : Nat) : FP.Value .fp32 :=
  if i / 256 % 192 = 0 ∧ i % 256 = 0 then Words.headParameter else zero32

def keyHeads (i : Nat) : FP.Value .fp32 :=
  if i / 512 % 256 = 0 ∧ i % 512 = 0 then Words.keyWeightParameter else zero32

private def cells (r : RegionName) (i : Nat) : Cell Word :=
  if r = "parameter2" then fp (queryHeads i)
  else if r = "parameter4" then fp Words.keyGammaParameter
  else if r = "parameter5" then fp (keyHeads i)
  else WitnessInput.cells r i

def sample : State Word := { WitnessInput.sample with mem := cells }

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (WitnessInput.keyProjection j.1.val))
          (Fin.cases (fun _ => store32 Words.keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun j => store16 (tokens j.1.val)) (fun i => Fin.elim0 i))))))))

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun channel => (channel.buf, channel.shape.headD 0)

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (regionSizes.lookup r).getD 0 else 0

private theorem channel_bounded (channel : IOChannel) (shape : channel.shape = [bounds channel.buf]) :
    ∀ index : TileIndex channel.shape, TileShape.linearIndex channel.shape index < bounds channel.buf := by
  rw [shape]
  intro index
  rw [linear_cell]
  exact index.1.isLt

private theorem scratch_shapes :
    io.scratch.all (fun channel => decide (channel.shape = [bounds channel.buf])) = Bool.true := by
  decide +kernel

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
    change Cell.mk .real (store32 (WitnessInput.keyProjection (TileShape.linearIndex [294912] j))) =
      Cell.mk .real (store32 (WitnessInput.keyProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [1048576] at j
    change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [1048576] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

theorem admitted : IO.FP.admissible inputs := trivial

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

theorem candidate_source :
    Kernels.candidate.surfaceBody =
      VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody := rfl

#axiomsClean typed
#axiomsClean admitted
#axiomsClean bounded
#axiomsClean candidate_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness

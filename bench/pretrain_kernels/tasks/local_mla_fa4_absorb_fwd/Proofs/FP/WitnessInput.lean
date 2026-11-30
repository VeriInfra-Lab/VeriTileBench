import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalTailBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (fp rawProjection queryProjection queryHeads tokens witnessCells
    linear_cell originalTailPorts OriginalTailFits)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 20000000

/-- The 512 normalized key lanes begin at sixteen. The rotary tail begins at zero. -/
def keyProjection (i : Nat) : FP.Value .fp32 :=
  if i / 512 < 512 ∧ i % 512 = 0 then rawProjection else zero32

/-- Each head has one nonzero key projection coefficient and zero value weights. -/
def keyHeads (i : Nat) : FP.Value .fp32 :=
  if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeightParameter else zero32

def cells (r : RegionName) (i : Nat) : Cell Word :=
  if r = "parameter3" then fp (keyProjection i)
  else if r = "parameter4" then fp ScoreWitness.keyGammaParameter
  else if r = "parameter5" then fp (keyHeads i)
  else witnessCells r i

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
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun c => (c.buf, c.shape.headD 0)

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (regionSizes.lookup r).getD 0 else 0

private theorem bounded_channel (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_cell]
  exact j.1.isLt

private theorem scratch_shapes :
    io.scratch.all (fun p => decide (p.shape = [bounds p.buf])) = Bool.true := by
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
    have shape := of_decide_eq_true (List.all_eq_true.mp scratch_shapes c member)
    exact bounded_channel c shape j

private theorem original_capacities :
    originalTailPorts.all (fun p => decide (p.2 ≤ bounds p.1)) = Bool.true := by
  decide +kernel

theorem original_tail_fits : OriginalTailFits bounds :=
  fun r n listed => of_decide_eq_true (List.all_eq_true.mp original_capacities (r,n) listed)

#axiomsClean typed
#axiomsClean bounded
#axiomsClean original_tail_fits
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput

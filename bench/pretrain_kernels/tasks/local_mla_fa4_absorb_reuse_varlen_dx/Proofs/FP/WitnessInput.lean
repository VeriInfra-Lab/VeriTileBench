import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalTailBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp rawProjection queryProjection queryHeads tokens witnessCells
    linear_cell)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 20000000

/-- The 512 normalized key lanes begin at sixteen. The rotary tail begins at zero. -/
def keyProjection (i : Nat) : FP.Value .fp32 :=
  if i / 512 < 512 ∧ i % 512 = 0 then rawProjection else zero32

/-- Each head has one nonzero key projection coefficient and zero value weights. -/
def keyHeads (i : Nat) : FP.Value .fp32 :=
  if i / 512 % 256 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeightParameter else zero32

def cells (r : RegionName) (i : Nat) : Cell Word :=
  if r = "parameter3" then fp (keyProjection i)
  else if r = "parameter4" then fp local_mla_fa4_absorb_fwd.ScoreWitness.keyGammaParameter
  else if r = "parameter5" then fp (keyHeads i)
  else if r = "input1" then bf plus16
  else witnessCells r i

def sample : State Word :=
  { VeriTile.Triton.FP.PermutePair.sample with mem := cells }

abbrev io := IO.FP.io Word

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 local_mla_fa4_absorb_fwd.ScoreWitness.keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                (Fin.cases (fun j => store16 (tokens j.1.val))
                  (Fin.cases (fun _ => store16 plus16) (fun i => Fin.elim0 i)))))))))

theorem gradient : MemoryAs sample "input1" 65536 (fun _ => bf plus16) :=
  fun _ _ => rfl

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
  · change TileIndex [65536] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [65536] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

abbrev bounds := BufferBounds.bounds

private theorem bounded_channel (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_cell]
  exact j.1.isLt

private def scratchShape (p : IOChannel) : Bool :=
  decide (p.shape = [bounds p.buf])

private theorem scratch_append (n : Nat)
    (part : ((io.scratch.drop n).take 48).all scratchShape = Bool.true)
    (rest : (io.scratch.drop (n + 48)).all scratchShape = Bool.true) :
    (io.scratch.drop n).all scratchShape = Bool.true := by
  have next : ((io.scratch.drop n).drop 48).all scratchShape = Bool.true := by
    rw [List.drop_drop]
    exact rest
  rw [← List.take_append_drop 48 (io.scratch.drop n), List.all_append, part, next]
  rfl

private theorem scratch_0 :
    ((io.scratch.drop 0).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_48 :
    ((io.scratch.drop 48).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_96 :
    ((io.scratch.drop 96).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_144 :
    ((io.scratch.drop 144).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_192 :
    ((io.scratch.drop 192).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_240 :
    ((io.scratch.drop 240).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_288 :
    ((io.scratch.drop 288).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_336 :
    ((io.scratch.drop 336).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_384 :
    ((io.scratch.drop 384).take 48).all scratchShape = Bool.true := by
  decide +kernel

private theorem scratch_shapes : io.scratch.all scratchShape = Bool.true := by
  change (io.scratch.drop 0).all scratchShape = Bool.true
  refine scratch_append 0 scratch_0 ?_
  change (io.scratch.drop 48).all scratchShape = Bool.true
  refine scratch_append 48 scratch_48 ?_
  change (io.scratch.drop 96).all scratchShape = Bool.true
  refine scratch_append 96 scratch_96 ?_
  change (io.scratch.drop 144).all scratchShape = Bool.true
  refine scratch_append 144 scratch_144 ?_
  change (io.scratch.drop 192).all scratchShape = Bool.true
  refine scratch_append 192 scratch_192 ?_
  change (io.scratch.drop 240).all scratchShape = Bool.true
  refine scratch_append 240 scratch_240 ?_
  change (io.scratch.drop 288).all scratchShape = Bool.true
  refine scratch_append 288 scratch_288 ?_
  change (io.scratch.drop 336).all scratchShape = Bool.true
  refine scratch_append 336 scratch_336 ?_
  change (io.scratch.drop 384).all scratchShape = Bool.true
  refine scratch_append 384 scratch_384 ?_
  change (io.scratch.drop 432).all scratchShape = Bool.true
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

#axiomsClean admitted
#axiomsClean typed
#axiomsClean gradient
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.WitnessInput

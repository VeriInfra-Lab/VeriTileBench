import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateParameters
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ExactPortBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalTailBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp rawProjection queryProjection queryHeads tokens witnessCells
    linear_cell)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 20000000

open local_mla_fa4_absorb_dx.WitnessInput (keyProjection keyHeads)

open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseUpstream (outputProjection)
open SparseOverflowWords (upstream)

private abbrev base := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseUpstream.sample

def sample : State Word :=
  {base with mem := fun r i => if r = "input1" then bf (upstream i) else base.mem r i}

abbrev io := IO.FP.io Word

def inputs : io.Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 local_mla_fa4_absorb_fwd.ScoreWitness.keyGammaParameter)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun j => store32 (outputProjection j.1.val))
                (Fin.cases (fun j => store16 (tokens j.1.val))
                  (Fin.cases (fun j => store16 (upstream j.1.val)) (fun i => Fin.elim0 i)))))))))

theorem gradient : MemoryAs sample "input1" 131072 (fun i => bf (upstream i)) :=
  fun _ _ => rfl

theorem front (s : State Word) (memory : s.mem = sample.mem) :
    local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters.Inputs s := by
  constructor <;> (intro i _; rw [memory]; rfl)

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
  · change TileIndex [524288] at j
    change Cell.mk .real (store32 (outputProjection (TileShape.linearIndex [524288] j))) =
      Cell.mk .real (store32 (outputProjection j.1.val))
    rw [linear_cell]
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (upstream (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (upstream j.1.val))
    rw [linear_cell]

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

#axiomsClean front
#axiomsClean admitted
#axiomsClean typed
#axiomsClean gradient
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseInput

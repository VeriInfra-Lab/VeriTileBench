import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ExactPortBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.IO

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.HD256NonAbsorbScore (queryProjection queryHeads keyProjection keyHeads tokens linear_cell)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private abbrev forward := VeriTile.Triton.FP.HD256NonAbsorbScore.sample

/-- Extend the matching forward input with an all-zero BF16 upstream gradient. -/
def sample : State Word :=
  { forward with mem := fun r i => if r = "input1" then bf plus16 else forward.mem r i }

abbrev io := IO.FP.io Word

def inputs : (IO.FP.io Word).Inputs :=
  Fin.cases (fun j => store32 (queryProjection j.1.val))
    (Fin.cases (fun _ => store32 zero32)
      (Fin.cases (fun j => store32 (queryHeads j.1.val))
        (Fin.cases (fun j => store32 (keyProjection j.1.val))
          (Fin.cases (fun _ => store32 zero32)
            (Fin.cases (fun j => store32 (keyHeads j.1.val))
              (Fin.cases (fun _ => store32 zero32)
                  (Fin.cases (fun j => store16 (tokens j.1.val)) (Fin.cases (fun _ => store16 plus16) (fun i => Fin.elim0 i)))))))))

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
  · change TileIndex [65536] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [65536] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

theorem upstream (job : Invocation Word) : MemoryAs (job.initial sample) "input1" 65536 (fun _ => bf plus16) := by
  intro i _
  rw [Invocation.initial_mem]
  rfl

theorem parameters (job : Invocation Word) :
    local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Input (job.initial sample) := by
  constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)

#axiomsClean parameters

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


#axiomsClean typed
#axiomsClean admitted
#axiomsClean bounded
#axiomsClean upstream
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.WitnessInput

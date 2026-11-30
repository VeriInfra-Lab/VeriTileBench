import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.IO

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000

namespace FPWitness

def fixedPositions : List Int := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 48, 49, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 60, 61, 62, 63, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 52, 53, 54, 55, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 56, 57, 58, 59, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]

def sampleCells (r : RegionName) (i : Nat) : Cell Word :=
    if r = "input0" then (Cell.mk .bf16 (store16 plus16)) else
    if r = "input1" then (Cell.mk .bf16 (store16 plus16)) else
    if r = "constantee33028f0f" then (Cell.mk .int (fixedPositions.getD i 0)) else
    Cell.mk .real (store32 zero32)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := sampleCells}

def vals : (IO.FP.io Word).Inputs := by
  refine (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))))))))))
  · exact fun _=>store32 zero32
  · exact fun _=>store32 zero32
  · exact fun _=>store32 zero32
  · exact fun _=>store32 zero32
  · exact fun _=>store32 zero32
  · exact fun _=>store32 zero32
  · exact fun _=>store32 zero32
  · exact fun _=>store16 plus16
  · exact fun _=>store16 plus16
  · exact fun j=>fixedPositions.getD j.1.val 0

theorem inputs : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  fin_cases i <;> try rfl
  all_goals
    change Cell.mk .int (fixedPositions.getD (TileShape.linearIndex [128] j) 0) =
      Cell.mk .int (fixedPositions.getD j.1.val 0)
    simp [TileShape.linearIndex,TileShape.product]

theorem admissible : IO.FP.admissible vals := by
  intro j
  rfl


#axiomsClean inputs
#axiomsClean admissible

end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad

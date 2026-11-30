import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail16
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail17
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.RopeBF16AddZero
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

def referenceHigh (s : State Word) (n : Nat) : Word :=
  if 64≤n%128 then
    (s.mem "vneg_2" (n/262144%2*131072+n/16384%16*8192+n/128%128*64+(n%128-64)%64)).read .bf16
  else store16 plus16

def referenceLow (s : State Word) (n : Nat) : Word :=
  if n%128<64 then
    (s.mem "vmul_9" (n/262144%2*262144+n/16384%16*16384+n/128%128*128+(n%128+64)%128)).read .bf16
  else store16 plus16

def candidateRotation (s : State Word) (n : Nat) : Word :=
  if n%128<64 then
    (s.mem "candidate_vmul_7" (n/4096%128*4096+n/2048%2*2048+n/128%16*128+(n%128+64)%128)).read .bf16
  else
    (s.mem "candidate_vneg_1" (n/4096%128*2048+n/2048%2*1024+n/128%16*64+(n%128-64)%64)).read .bf16

theorem zero_not_negative_encoding :
    (VeriTile.Triton.FP.PermutePair.store32 (Value.zero .fp32)).binary64 ≠
      VeriTile.Triton.FP.PermutePair.minus64 := by decide +kernel

theorem narrow_positive_zero :
    FP.cast .bf16 .ieeeValue (VeriTile.Triton.FP.PermutePair.store32 (Value.zero .fp32)).f32 =
      plus16 := by decide +kernel

theorem high_cell (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal16 rest rows s).val.mem "vslice_backward" i.val = Cell.mk .bf16 (referenceHigh s i.val) := by
  simp only [runOriginal16]
  rw [PointwiseScratch.dense_at rows "vslice_backward" _ _ _ i.isLt]
  have cut := Nat.mod_lt i.val (by decide : 0<128)
  simp [referenceHigh,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,model,phaseBase,graphModel,graphScalar,cut,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero]
  simp only [Nat.mod_one,and_true]
  split
  · rfl
  · norm_num
    rw [if_neg zero_not_negative_encoding,narrow_positive_zero]

theorem low_cell (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal17 rest rows s).val.mem "vslice_backward_1" i.val = Cell.mk .bf16 (referenceLow s i.val) := by
  simp only [runOriginal17]
  rw [PointwiseScratch.dense_at rows "vslice_backward_1" _ _ _ i.isLt]
  simp [referenceLow,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero]
  simp only [Nat.mod_one,and_true]
  split
  · rfl
  · norm_num
    rw [if_neg zero_not_negative_encoding,narrow_positive_zero]

theorem rotation_cell (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runCandidate15 rest rows s).val.mem "candidate_vcat_3" i.val = Cell.mk .bf16 (candidateRotation s i.val) := by
  simp only [runCandidate15]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ _ i.isLt]
  simp [candidateRotation,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero]

#axiomsClean high_cell
#axiomsClean low_cell
#axiomsClean rotation_cell
end
end VeriTile.Triton.FP.RopeLayout.Gradient

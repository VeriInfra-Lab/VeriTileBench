import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Index
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.RopeBF16ProductNeg
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.FrequencyExecution
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
noncomputable section

/-- The BF16 operations used by the two checked-in rotations are exact
software words, with independent real-valued primitives inherited. -/
def rotationRest (rest : Algebra Word) : Algebra Word :=
  {rest with
    binary := fun p d op x y => match d,op with
      | .bf16,.mul => store16 (FP.mul .ieeeValue x.bf y.bf)
      | .bf16,.sub => store16 (FP.sub .ieeeValue x.bf y.bf)
      | _,_ => rest.binary p d op x y
    unary := fun p op x => match op with
      | .neg .bf16 => store16 x.bf.neg
      | _ => rest.unary p op x}

def tailRest (rest : Algebra Word) := Forward.selected (rotationRest rest)
abbrev PairModel (rest : Algebra Word) := model (tailRest rest)

def bfRead (s : State Word) (r : RegionName) (j : Nat) : FP.Value .bf16 :=
  ((s.mem r j).read .bf16).bf

def bfCell (v : FP.Value .bf16) : Cell Word := Cell.mk .bf16 (store16 v)

theorem bf_read (s : State Word) (r : RegionName) (j : Nat) (v : FP.Value .bf16)
    (h : s.mem r j=bfCell v) : bfRead s r j=v := by
  unfold bfRead
  rw [h]
  rfl

theorem mul_bfloat (rest : Algebra Word) (x y : Word) :
    (PairModel rest).binary none .bf16 .mul x y=store16 (FP.mul .ieeeValue x.bf y.bf) := rfl

theorem sub_bfloat (rest : Algebra Word) (x y : Word) :
    (PairModel rest).binary none .bf16 .sub x y=store16 (FP.sub .ieeeValue x.bf y.bf) := rfl

theorem add_bfloat (rest : Algebra Word) (x y : Word) :
    (PairModel rest).binary none .bf16 .add x y=store16 (FP.add .ieeeValue x.bf y.bf) := rfl

theorem neg_bfloat (rest : Algebra Word) (x : Word) :
    (PairModel rest).unary none (.neg .bf16) x=store16 x.bf.neg := rfl

theorem cast_bfloat (rest : Algebra Word) (x : Word) :
    (PairModel rest).cast none .bf16 .bf16 x=x := rfl

#axiomsClean mul_bfloat
#axiomsClean sub_bfloat
#axiomsClean add_bfloat
#axiomsClean neg_bfloat
#axiomsClean cast_bfloat
end
end VeriTile.Triton.FP.RopeLayout.Interleave

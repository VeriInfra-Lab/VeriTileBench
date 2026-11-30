import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Source
import VeriTile.Triton.Float.GuardedProgramIO
import VeriTile.Triton.Float.ScalarOps
import VeriTile.Triton.DSL.PythonConstants
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section

/-- Binary64 values are represented by their exact decoded magnitudes and
signs. Arithmetic rounds to binary64 with nearest-even and gradual underflow. -/
inductive Carrier where
  | word32 (word : FP.Value .fp32)
  | wide (word : FP.Decoded)
  deriving DecidableEq

def zero : Carrier := .word32 (FP.Value.zero .fp32)
instance : Inhabited Carrier := ⟨zero⟩

def narrowWord : Carrier → FP.Value .fp32
  | .word32 w => w
  | .wide (.finite negative magnitude) =>
    FP.round .fp32 .ieeeValue (if negative then -magnitude else magnitude) negative
  | .wide (.infinity negative) => .infinity .fp32 negative
  | .wide (.nan ..) => .qNaN .fp32

def wideWord : Carrier → FP.Decoded
  | .word32 w => w.decode
  | .wide w => w

def wideRound (q : Rat) (negativeZero : Bool := Bool.false) : FP.Decoded :=
  let negative := if q = 0 then negativeZero else decide (q < 0)
  match DSL.PythonConstants.roundBinary 53 (-1074) 1023 q with
  | some r => .finite negative r.abs
  | none => .infinity negative

def wideAdd : FP.Decoded → FP.Decoded → FP.Decoded
  | .nan .., _ | _, .nan .. => .nan Bool.false Bool.false (2^51)
  | .infinity a, .infinity b => if a = b then .infinity a else .nan Bool.false Bool.false (2^51)
  | .infinity a, _ | _, .infinity a => .infinity a
  | .finite a x, .finite b y =>
    wideRound ((if a then -x else x) + (if b then -y else y)) (a && b)

def add32 (a b : Carrier) : Carrier :=
  .word32 (FP.add .ieeeValue (narrowWord a) (narrowWord b))

def mul32 (a b : Carrier) : Carrier :=
  .word32 (FP.mul .ieeeValue (narrowWord a) (narrowWord b))

def add64 (a b : Carrier) : Carrier :=
  .wide (wideAdd (wideWord a) (wideWord b))

def add (p : Option ComputeDType) (a b : Carrier) : Carrier :=
  match p, a, b with
  | some .fp64, _, _ => add64 a b
  | none, .wide _, _ | none, _, .wide _ => add64 a b
  | _, _, _ => add32 a b

def reductionIndex {shape : TileShape} (ax : Fin shape.length) : (keep : Bool) →
    TileIndex (TileShape.reduceShape shape ax keep) →
    Fin (TileShape.axisDim shape ax) → TileIndex shape
  | Bool.false => TileShape.insertAxisIndex shape ax
  | Bool.true => TileShape.replaceAxisIndex shape ax

def sumValues (p : Option ComputeDType) {shape : TileShape} (ax : Fin shape.length)
    (keep : Bool) (a : Values Carrier .real shape) :
    Values Carrier .real (TileShape.reduceShape shape ax keep) :=
  fun i => (List.finRange (TileShape.axisDim shape ax)).foldl
    (fun acc k => add p acc (a (reductionIndex ax keep i k))) zero

/-- Source rounding for the two floating formats, including explicit
widening and narrowing. The only nonzero real literal in these programs is
the supplied decimal coefficient, interpreted as an exact rational before
its FP32 rounding. Other operations delegate to the residual algebra. -/
def model (rest : Algebra Carrier) (coefficient : Rat) : Algebra Carrier := by
  classical
  exact {rest with
    literal := fun p d x =>
      if x = 0 then
        if p = some .fp64 then .wide (.finite Bool.false 0) else zero
      else if x = (coefficient : ℝ) then
        if p = some .fp64 then .wide (wideRound coefficient)
        else .word32 (FP.round .fp32 .ieeeValue coefficient)
      else rest.literal p d x
    binary := fun p d op a b => match d, op with
      | .real, .add | .fp32, .add => add p a b
      | .real, .mul | .fp32, .mul => mul32 a b
      | _, _ => rest.binary p d op a b
    cast := fun p src dst x => match src, dst with
      | .real, .real => match p with
        | some .fp64 => .wide (wideWord x)
        | some .fp32 => .word32 (narrowWord x)
        | _ => x
      | _, _ => rest.cast p src dst x
    fp32Load := fun x => .word32 (narrowWord x)
    reduceSum := fun p {_} ax keep a => sumValues p ax keep a}

def first (row col : Nat) : Carrier :=
  if col = 0 then
    if row = 0 then .word32 (FP.Value.ofBits .fp32 0x4b800000)
    else if row = 1 then .word32 (FP.Value.ofBits .fp32 0x3f800000)
    else if row = 2 then .word32 (FP.Value.ofBits .fp32 0xcb800000)
    else zero
  else zero

def weight (col : Nat) : Carrier :=
  if col = 0 then .word32 (FP.Value.ofBits .fp32 0x3f800000) else zero

theorem literal_zero (rest : Algebra Carrier) (q : Rat) (d : FloatDType) :
    (model rest q).literal none d 0 = zero ∧ (model rest q).literal (some .fp32) d 0 = zero := by
  simp [model]

theorem literal_scale (rest : Algebra Carrier) (q : Rat) (hne : (q : ℝ) ≠ 0) :
    (model rest q).literal (some .fp32) .real (q : ℝ) =
      .word32 (FP.round .fp32 .ieeeValue q) := by
  simp [model, hne]

#axiomsClean literal_zero
#axiomsClean literal_scale
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph

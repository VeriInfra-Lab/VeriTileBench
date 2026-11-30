import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Source

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (profile dot32 dot16 dot16_available)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

abbrev p32 : Option ComputeDType := some .fp32
abbrev width := 128

def qValues (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [seq,width] :=
  fun i => (profile rest).cast p32 .bf16 .real
    ((mem "q" (i.1.val*width+i.2.1.val)).read .bf16)

def kValues (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [width,seq] :=
  fun i => (profile rest).cast p32 .bf16 .real
    ((mem "k" (i.2.1.val*width+i.1.val)).read .bf16)

def vValues (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [seq,width] :=
  fun i => (profile rest).cast p32 .bf16 .real
    ((mem "v" (i.1.val*width+i.2.1.val)).read .bf16)

def scale (rest : Algebra Carrier) :=
  Generic.scale (profile rest) (dot16 rest) (dot16_available rest)

def scaledScores (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [seq,seq] :=
  let M := profile rest
  fun i=>M.binary p32 .real .mul (M.cast p32 .real .real (dot32 (qValues rest seq mem) (kValues rest seq mem) i))
    (scale rest)

def scores (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [seq,seq] :=
  let M := profile rest
  fun i=>M.cast p32 .real .real (M.binary p32 .real .add (scaledScores rest seq mem i)
    (if i.1.val < i.2.1.val then M.negInf else M.literal p32 .real 0))

def exponentials (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [seq,seq] :=
  let M := profile rest
  let s := scores rest seq mem
  fun i=>M.unary p32 .exp (M.binary p32 .real .sub (s i)
    (M.reduceMax p32 (shape:=[seq,seq]) 1 Bool.true s (i.1,0,PUnit.unit)))

def probabilities (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [seq,seq] :=
  let M := profile rest
  let e := exponentials rest seq mem
  fun i=>M.binary p32 .real .div (e i)
    (M.reduceSum p32 (shape:=[seq,seq]) 1 Bool.true e (i.1,0,PUnit.unit))

def narrowProbabilities (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .bf16 [seq,seq] :=
  fun i=>(profile rest).cast none .real .bf16 (probabilities rest seq mem i)

def originalResult (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .bf16 [seq,width] :=
  fun i=>(profile rest).cast none .real .bf16 (dot32 (probabilities rest seq mem) (vValues rest seq mem) i)

def zeroAccumulator (rest : Algebra Carrier) (seq : Nat) : Values Carrier .bf16 [seq,width] :=
  fun _=>(profile rest).cast none .real .bf16 ((profile rest).literal none .real 0)

def nextAccumulator (rest : Algebra Carrier) (seq : Nat) (mem : RegionName → Nat → Cell Carrier)
    (key : Nat) (acc : Values Carrier .bf16 [seq,width]) :
    Values Carrier .bf16 [seq,width] :=
  let M := profile rest
  fun i=>
    let p := (mem "probabilities" (i.1.val*seq+key)).read .bf16
    let v := (mem "v" (key*width+i.2.1.val)).read .bf16
    M.cast none .bf16 .bf16 (M.binary p32 .bf16 .add (acc i) (M.binary p32 .bf16 .mul p v))

end
end VeriTile.Triton.FP.AttentionBF16Accum

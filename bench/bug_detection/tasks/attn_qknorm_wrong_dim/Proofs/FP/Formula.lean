import bench.bug_detection.tasks.attn_qknorm_wrong_dim.Proofs.FP.Model

namespace VeriTile.Triton.FP.QKNormDimension
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 6300000

def widen (rest : Algebra Carrier) {shape : TileShape} (x : Values Carrier .bf16 shape) :
    Values Carrier .real shape :=
  fun i=>(profile rest).cast p32 .bf16 .real (x i)

def loadedQuery (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (head : Nat) :
    Values Carrier .real [16,128] := widen rest (Generic.qValues mem 16 128 head)

def loadedKey (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (head : Nat) :
    Values Carrier .real [128,16] := widen rest (Generic.kValues mem 16 128 head)

def allQueries (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [16,2048] :=
  widen rest (fun i=>(mem "q" (((i.2.1.val/128)*16+i.1.val)*128+i.2.1.val%128)).read .bf16)

def allKeys (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [2048,16] :=
  widen rest (fun i=>(mem "k" (((i.1.val/128)*16+i.2.1.val)*128+i.1.val%128)).read .bf16)

def loadedWeight (rest : Algebra Carrier) (region : RegionName) (mem : RegionName → Nat → Cell Carrier)
    (i : Fin 128) : Carrier :=
  (profile rest).fp32Load ((mem region i.val).read .real)

def square (rest : Algebra Carrier) {shape : TileShape} (values : Values Carrier .real shape) :
    Values Carrier .real shape :=
  fun i=>(profile rest).binary p32 .real .mul (values i) (values i)

def inverse (rest : Algebra Carrier) (count : ℝ) (total : Carrier) : Carrier :=
  let M := profile rest
  let variance := M.binary p32 .real .div total (M.literal p32 .real count)
  M.unary p32 .rsqrt (M.binary p32 .real .add variance (M.literal p32 .real 0.000001))

def queryTotal (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier) (head : Nat)
    (row : Fin 16) : Carrier :=
  if candidate then
    (profile rest).reduceSum p32 (shape:=[16,2048]) 1 Bool.true (square rest (allQueries rest mem)) (row,0,PUnit.unit)
  else
    (profile rest).reduceSum p32 (shape:=[16,128]) 1 Bool.true (square rest (loadedQuery rest mem head)) (row,0,PUnit.unit)

def keyTotal (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier) (head : Nat)
    (col : Fin 16) : Carrier :=
  if candidate then
    (profile rest).reduceSum p32 (shape:=[2048,16]) 0 Bool.true (square rest (allKeys rest mem)) (0,col,PUnit.unit)
  else
    (profile rest).reduceSum p32 (shape:=[128,16]) 0 Bool.true (square rest (loadedKey rest mem head)) (0,col,PUnit.unit)

def applyNorm (rest : Algebra Carrier) (data inv weight : Carrier) : Carrier :=
  let M := profile rest
  M.cast none .real .bf16 (M.binary p32 .real .mul (M.binary p32 .real .mul data inv) weight)

def normalizedQuery (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier) (head : Nat) :
    Values Carrier .bf16 [16,128] :=
  fun i=>applyNorm rest (loadedQuery rest mem head i)
    (inverse rest (if candidate then 2048 else 128) (queryTotal rest candidate mem head i.1))
    (loadedWeight rest "qw" mem i.2.1)

def normalizedKey (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier) (head : Nat) :
    Values Carrier .bf16 [128,16] :=
  fun i=>applyNorm rest (loadedKey rest mem head i)
    (inverse rest (if candidate then 2048 else 128) (keyTotal rest candidate mem head i.2.1))
    (loadedWeight rest "kw" mem i.1)

def scores (rest : Algebra Carrier) (q : Values Carrier .bf16 [16,128]) (k : Values Carrier .bf16 [128,16]) :
    Values Carrier .real [16,16] :=
  let M := profile rest
  fun i=>M.cast p32 .real .real (M.binary p32 .real .add
    (M.binary p32 .real .mul
      (M.cast p32 .bf16 .real (M.cast none .fp32 .bf16 (dot rest q k i)))
      (Generic.scale M (dot rest) (dot_supported rest)))
    (if i.1.val < i.2.1.val then M.negInf else M.literal p32 .real 0))

def exponentials (rest : Algebra Carrier) (s : Values Carrier .real [16,16]) : Values Carrier .real [16,16] :=
  let M := profile rest
  fun i=>M.unary p32 .exp (M.binary p32 .real .sub (s i)
    (M.reduceMax p32 (shape:=[16,16]) 1 Bool.true s (i.1,0,PUnit.unit)))

def probabilities (rest : Algebra Carrier) (q : Values Carrier .bf16 [16,128]) (k : Values Carrier .bf16 [128,16]) :
    Values Carrier .bf16 [16,16] :=
  let M := profile rest
  let ex := exponentials rest (scores rest q k)
  fun i=>M.cast none .real .bf16 (M.binary p32 .real .div (ex i)
    (M.reduceSum p32 (shape:=[16,16]) 1 Bool.true ex (i.1,0,PUnit.unit)))

def result (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (head : Nat)
    (q : Values Carrier .bf16 [16,128]) (k : Values Carrier .bf16 [128,16]) :
    Values Carrier .bf16 [16,128] :=
  fun i=>(profile rest).cast none .fp32 .bf16 (dot rest (probabilities rest q k) (Generic.vValues mem 16 128 head) i)

end
end VeriTile.Triton.FP.QKNormDimension

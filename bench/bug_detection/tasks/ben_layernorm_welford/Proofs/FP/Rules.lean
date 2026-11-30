import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Words

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem read_written {α : Type} [Inhabited α] (dtype : TileDType) (a : FP.Structural.Value α dtype) :
    (Cell.mk dtype a).read dtype=a := by simp [Cell.read]

theorem from_nat (rest : Algebra Carrier) (p : Option ComputeDType) (n : Nat) :
    (model rest).fromNat p n=value32 (fromNatWord n) := rfl

theorem width_literal (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 2048.0=value32 (fromNatWord 2048) := by
  change (if (2048.0:ℝ)=2048 then value32 (fromNatWord 2048) else _)=_
  rw [if_pos (by norm_num)]

theorem width_integer_literal (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 2048=value32 (fromNatWord 2048) := by
  change (if (2048:ℝ)=2048 then value32 (fromNatWord 2048) else _)=_
  rw [if_pos rfl]

theorem chunk_literal (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 256=value32 (fromNatWord 256) := by
  change (if (256:ℝ)=2048 then _ else if (256:ℝ)=256
    then value32 (fromNatWord 256) else _)=_
  rw [if_neg (by norm_num),if_pos rfl]

theorem epsilon_literal (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0.000001=value32 eps32 := by
  change (if (0.000001:ℝ)=2048 then _ else if (0.000001:ℝ)=256 then _ else if (0.000001:ℝ)=0.000001
    then value32 eps32 else _)=_
  rw [if_neg (by norm_num),if_neg (by norm_num),if_pos rfl]

theorem constant_load (rest : Algebra Carrier) (x : Carrier) : (model rest).fp32Load x=x := rfl

theorem same_precision (rest : Algebra Carrier) (p : Option ComputeDType) (x : Carrier) :
    (model rest).cast p .real .real x=x := rfl

theorem widen (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).cast p .bf16 .real (value16 large16)=value32 large32 :=
  congrArg value32 cast_large

theorem narrow (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (value32 a)=value16 (FP.cast .bf16 .ieeeValue a) := rfl

theorem add (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .add (value32 a) (value32 b)=value32 (FP.add .ieeeValue a b) := rfl

theorem sub (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .sub (value32 a) (value32 b)=value32 (FP.sub .ieeeValue a b) := rfl

theorem mul (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .mul (value32 a) (value32 b)=value32 (FP.mul .ieeeValue a b) := rfl

theorem div (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .div (value32 a) (value32 b)=value32 (FP.div .ieeeValue a b) := rfl

theorem sum_const (rest : Algebra Carrier) (p : Option ComputeDType) (rows cols : Nat)
    (a : FP.Value .fp32) (i : TileIndex [rows,1]) :
    (model rest).reduceSum p (shape:=[rows,cols]) 1 Bool.true (fun _=>value32 a) i =
      value32 ((List.finRange cols).foldl (fun acc _=>FP.add .ieeeValue acc a) zero32) := rfl

theorem whole_sum_const (rest : Algebra Carrier) (p : Option ComputeDType) (rows cols : Nat)
    (a : FP.Value .fp32) :
    (model rest).reduceSum p (shape:=[rows,cols]) 1 Bool.true (fun _=>value32 a) =
      fun _ => value32 ((List.finRange cols).foldl (fun acc _=>FP.add .ieeeValue acc a) zero32) :=
  funext (sum_const rest p rows cols a)

theorem bop_const {A B C : Type} (f : A → B → C) {a b o : TileShape}
    (bc : Broadcast a b o) (x : A) (y : B) :
    FP.Structural.bop f bc (fun _=>x) (fun _=>y)=fun _=>f x y := rfl

theorem chunk_large_sum (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat) :
    (model rest).reduceSum p (shape:=[rows,256]) 1 Bool.true (fun _=>value32 large32) =
      fun _=>value32 chunkTotal := by rw [whole_sum_const,chunk_sum]

theorem row_large_sum (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat) :
    (model rest).reduceSum p (shape:=[rows,2048]) 1 Bool.true (fun _=>value32 large32) =
      fun _=>value32 posInf32 := by rw [whole_sum_const,full_sum]

theorem chunk_zero_sum (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat) :
    (model rest).reduceSum p (shape:=[rows,256]) 1 Bool.true (fun _=>value32 zero32) =
      fun _=>value32 zero32 := by rw [whole_sum_const,sum_zero]

theorem row_inf_sum (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat) :
    (model rest).reduceSum p (shape:=[rows,2048]) 1 Bool.true (fun _=>value32 posInf32) =
      fun _=>value32 posInf32 := by
  rw [whole_sum_const]
  have inf : (List.finRange 2048).foldl (fun a _=>FP.add .ieeeValue a posInf32) zero32=posInf32 := sum_inf 2047
  rw [inf]

theorem posinf_rsqrt (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).unary p .rsqrt (value32 posInf32)=value32 zero32 := by
  change (if posInf32=posInf32 then value32 zero32
    else if posInf32=eps32 then value32 invEpsilon
    else (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).unary p .rsqrt (value32 posInf32))=_
  rw [if_pos rfl]

theorem eps_rsqrt (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).unary p .rsqrt (value32 eps32)=value32 invEpsilon := by
  change (if eps32=posInf32 then value32 zero32 else if eps32=eps32 then value32 invEpsilon
    else (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).unary p .rsqrt (value32 eps32))=_
  rw [if_neg (by decide +kernel),if_pos rfl]

theorem zero_square : FP.mul .ieeeValue zero32 zero32=zero32 := by decide +kernel

theorem divide_zero_final : FP.div .ieeeValue zero32 (fromNatWord 2048)=zero32 := by decide +kernel

theorem step_mean (n : Nat) (start : 1≤n) (stop : n<8) :
    FP.add .ieeeValue large32
      (FP.mul .ieeeValue zero32 (FP.div .ieeeValue (fromNatWord 256) (fromNatWord (n*256+256))))=large32 := by
  interval_cases n <;> decide +kernel

theorem step_m2 (n : Nat) (start : 1≤n) (stop : n<8) :
    FP.add .ieeeValue (FP.add .ieeeValue zero32 zero32)
      (FP.mul .ieeeValue zero32
        (FP.div .ieeeValue (fromNatWord ((n*256)*256)) (fromNatWord (n*256+256))))=zero32 := by
  interval_cases n <;> decide +kernel

end
end VeriTile.Triton.FP.LayerNormWelford

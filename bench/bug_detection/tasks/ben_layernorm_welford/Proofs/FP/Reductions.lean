import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Rules

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

def uniformMean (rest : Algebra Carrier) (rows cols : Nat) : Values Carrier .real [rows,1] :=
  let M := model rest
  let total := M.reduceSum (some .fp32) (shape:=[rows,cols]) 1 Bool.true (fun _=>value32 large32)
  bop (M.binary (some .fp32) .real .div) Broadcast.scalarR total (fun _=>value32 (fromNatWord cols))

def uniformM2 (rest : Algebra Carrier) (rows cols : Nat) : Values Carrier .real [rows,1] :=
  let M := model rest
  let centered : Values Carrier .real [rows,cols] :=
    bop (M.binary (some .fp32) .real .sub) Broadcast.nil.consR.consSame
      (fun _=>value32 large32) (uniformMean rest rows cols)
  M.reduceSum (some .fp32) (shape:=[rows,cols]) 1 Bool.true
    (bop (M.binary (some .fp32) .real .mul) Broadcast.nil.consSame.consSame centered centered)

theorem chunk_mean (rest : Algebra Carrier) (rows : Nat) :
    uniformMean rest rows 256=fun _=>value32 large32 := by
  simp only [uniformMean,chunk_large_sum]
  funext i
  exact congrArg value32 averaged_chunk

theorem chunk_m2 (rest : Algebra Carrier) (rows : Nat) :
    uniformM2 rest rows 256=fun _=>value32 zero32 := by
  simp only [uniformM2,chunk_mean,bop_const,sub,centered_chunk,mul,zero_square,chunk_zero_sum] <;> rfl

theorem row_mean (rest : Algebra Carrier) (rows : Nat) :
    uniformMean rest rows 2048=fun _=>value32 posInf32 := by
  simp only [uniformMean,row_large_sum]
  funext i
  exact congrArg value32 original_mean

theorem row_m2 (rest : Algebra Carrier) (rows : Nat) :
    uniformM2 rest rows 2048=fun _=>value32 posInf32 := by
  simp only [uniformM2,row_mean,bop_const,sub,original_centered,mul,original_square,row_inf_sum] <;> rfl

def nextMean (rest : Algebra Carrier) (rows n : Nat) : Values Carrier .real [rows,1] :=
  let M := model rest
  let delta := bop (M.binary (some .fp32) .real .sub) Broadcast.nil.consSame.consSame
    (uniformMean rest rows 256) (fun _=>value32 large32)
  bop (M.binary (some .fp32) .real .add) Broadcast.nil.consSame.consSame
    (fun _=>value32 large32)
    (bop (M.binary (some .fp32) .real .mul) Broadcast.scalarR delta
      (fun _=>value32 (FP.div .ieeeValue (fromNatWord 256) (fromNatWord (n*256+256)))))

def nextM2 (rest : Algebra Carrier) (rows n : Nat) : Values Carrier .real [rows,1] :=
  let M := model rest
  let delta := bop (M.binary (some .fp32) .real .sub) Broadcast.nil.consSame.consSame
    (uniformMean rest rows 256) (fun _=>value32 large32)
  bop (M.binary (some .fp32) .real .add) Broadcast.nil.consSame.consSame
    (bop (M.binary (some .fp32) .real .add) Broadcast.nil.consSame.consSame
      (fun _=>value32 zero32) (uniformM2 rest rows 256))
    (bop (M.binary (some .fp32) .real .mul) Broadcast.scalarR
      (bop (M.binary (some .fp32) .real .mul) Broadcast.nil.consSame.consSame delta delta)
      (fun _=>value32 (FP.div .ieeeValue (fromNatWord (n*256*256)) (fromNatWord (n*256+256)))))

theorem next_mean_word (rest : Algebra Carrier) (rows n : Nat) (lo : 1≤n) (hi : n<8) :
    nextMean rest rows n=fun _=>value32 large32 := by
  simp only [nextMean,chunk_mean,bop_const,sub,centered_chunk,mul,add,step_mean n lo hi]

theorem next_m2_word (rest : Algebra Carrier) (rows n : Nat) (lo : 1≤n) (hi : n<8) :
    nextM2 rest rows n=fun _=>value32 zero32 := by
  simp only [nextM2,chunk_mean,chunk_m2,bop_const,sub,centered_chunk,mul,add,zero_square,step_m2 n lo hi]

def originalLane (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,1]) : Carrier :=
  let M := model rest
  let p := some ComputeDType.fp32
  let f := M.binary p .real .sub (value32 large32) (uniformMean rest rows 2048 i)
  let variance := M.binary p .real .add
    (M.binary p .real .div (uniformM2 rest rows 2048 i) (value32 (fromNatWord 2048))) (value32 eps32)
  let z := M.binary p .real .mul f (M.unary p .rsqrt variance)
  M.cast none .real .bf16 (M.binary p .real .add (M.binary p .real .mul (value32 one32) z) (value32 zero32))

theorem original_lane_word (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,1]) :
    originalLane rest rows i=value16 nanOutput := by
  simp only [originalLane,row_mean,row_m2,div,original_mean,sub,original_centered,add,original_variance,
    posinf_rsqrt,mul,original_normalized,narrow,original_result]

end
end VeriTile.Triton.FP.LayerNormWelford

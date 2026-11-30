import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.ScoreProducts

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] dotWords16 in
theorem first_original_dot_words (rest : Algebra Word) (s : State Word)
    (query : QueryConcat s) (key : KeyConcat s) (col : Fin 128) :
    dotCell4 rest (queryMatrix4 (lanes:=576) s 0) (keyMatrix4 s 0) ((0:Fin 128),col,PUnit.unit) =
      bf16Cell (firstScores col) := by
  let a : Values Word .bf16 [128,576] := queryMatrix4 s 0
  let b : Values Word .bf16 [576,128] := keyMatrix4 s 0
  have left (lane : Fin 576) : (a ((0:Fin 128),lane,PUnit.unit)).bf=finiteWord (lane.val=0) := by
    change ((s.mem "vcat" (addressLeft4 0 ((0:Fin 128),lane,PUnit.unit))).read .bf16).bf = _
    rw [query_address4,query lane,read_bf16_cell]
    rfl
  have right (lane : Fin 576) : (b (lane,col,PUnit.unit)).bf=finiteWord (col.val=1 ∧ lane.val=0) := by
    change ((s.mem "vcat_1" (addressRight4 0 (lane,col,PUnit.unit))).read .bf16).bf = _
    rw [key_address4,key col lane,read_bf16_cell]
    rfl
  change dotCell4 rest a b ((0:Fin 128),col,PUnit.unit)=_
  unfold dotCell4
  rw [ordered_dot_bf16]
  change bf16Cell (FP.cast .bf16 .ieeeValue (dotWords16 a b ((0:Fin 128),col,PUnit.unit))) = _
  exact congrArg bf16Cell (bf16_scores_from_lanes (by decide) a b 0 col left right)

#axiomsClean first_original_dot_words

end
end VeriTile.Triton.FP.FA4MLA.Prefill

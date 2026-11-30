import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.OriginalExecution0
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.OriginalExecution1
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.CandidateExecution0
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.CandidateExecution1

namespace VeriTile.Triton.FP.MLPConcatFwd
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem dot_column (rest : Algebra Carrier) {rows count cols extended : Nat}
    (a : Values Carrier .bf16 [rows,count]) (b : Values Carrier .bf16 [count,cols])
    (c : Values Carrier .bf16 [rows,count]) (d : Values Carrier .bf16 [count,extended])
    (row : Fin rows) (column : Fin cols) (other : Fin extended)
    (sameA : ∀ i : Fin count, a (row,i,PUnit.unit)=c (row,i,PUnit.unit))
    (sameB : ∀ i : Fin count, b (i,column,PUnit.unit)=d (i,other,PUnit.unit)) :
    dot rest a b (row,column,PUnit.unit)=dot rest c d (row,other,PUnit.unit) := by
  let M := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
    (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest)
  let init := M.literal (some .fp32) .fp32 0
  let go (v w : Fin count → Carrier) (acc : Carrier) (i : Fin count) :=
    M.binary (some .fp32) .fp32 .add acc (M.binary (some .fp32) .fp32 .mul
      (M.cast (some .fp32) .bf16 .fp32 (v i)) (M.cast (some .fp32) .bf16 .fp32 (w i)))
  have sameLeft : (fun i : Fin count=>a (row,i,PUnit.unit))=fun i=>c (row,i,PUnit.unit) :=
    funext sameA
  have sameRight : (fun i : Fin count=>b (i,column,PUnit.unit))=fun i=>d (i,other,PUnit.unit) :=
    funext sameB
  change (List.finRange count).foldl (go (fun i=>a (row,i,PUnit.unit)) (fun i=>b (i,column,PUnit.unit))) init =
    (List.finRange count).foldl (go (fun i=>c (row,i,PUnit.unit)) (fun i=>d (i,other,PUnit.unit))) init
  rw [sameLeft,sameRight]

theorem matrix_point {rows cols : Nat} (region : RegionName)
    (values : TileIndex [rows,cols] → Cell Carrier) (s : State Carrier) (r : Fin rows) (c : Fin cols) :
    ((TileShape.allIndices [rows,cols]).foldl
      (fun t j=>t.write region (j.1.val*cols+j.2.1.val) (values j)) s).mem
        region (r.val*cols+c.val)=values (r,c,PUnit.unit) := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.read [rows,cols] region values s (r,c,PUnit.unit)

theorem cell_value (a : Carrier) : (Cell.mk .bf16 a).read .bf16=a := by simp [Cell.read]

theorem cast_same (rest : Algebra Carrier) (a : Carrier) :
    (profile rest).cast none .bf16 .bf16 a=a := rfl

theorem concat_weight (rest : Algebra Carrier) (n : Nat) (s : State Carrier) (r : Fin 12288) (c : Fin 2048)
    (inside : r.val*2048+c.val<n) :
    ((execCandidate3 rest n s).val.mem "candidate_vcat" (r.val*2048+c.val)).read .bf16=
      if r.val<6144 then (s.mem "candidate_vmul" (r.val*2048+c.val)).read .bf16
      else (s.mem "candidate_vmul_1" ((r.val-6144)*2048+c.val)).read .bf16 := by
  have hr := r.isLt
  have hc := c.isLt
  have quotient : (r.val*2048+c.val)/2048=r.val := by omega
  have rowIndex : ((r.val*2048+c.val)/2048)%12288=r.val := by omega
  have colIndex : (r.val*2048+c.val)%2048=c.val := by omega
  simp only [execCandidate3]
  rw [PointwiseScratch.dense_at n "candidate_vcat" _ _ _ inside]
  simp only [cell_value,cast_same,ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,Nat.sub_zero,rowIndex,colIndex,quotient,Nat.mod_eq_of_lt hr]
  by_cases first : r.val<6144
  · have small : r.val%6144=r.val := Nat.mod_eq_of_lt first
    simp only [first,if_true,small]
  · have remaining : (r.val-6144)%6144=r.val-6144 := Nat.mod_eq_of_lt (by omega)
    simp only [first,if_false,remaining]


theorem projection3 (rest : Algebra Carrier) (n : Nat) (left right : State Carrier)
    (row : Fin n) (col : Fin 6144) (other : Fin 12288)
    (sameLeft : ∀ lane : Fin 2048,
      (left.mem "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048)))).read .bf16=
        (right.mem "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048)))).read .bf16)
    (sameRight : ∀ lane : Fin 2048,
      (left.mem "vmul" ((((col.val % 6144) * 2048) + (lane.val % 2048)))).read .bf16=
        (right.mem "candidate_vcat" ((((other.val % 12288) * 2048) + (lane.val % 2048)))).read .bf16) :
    (execOriginal3 rest n left).val.mem "vmm" (row.val*6144+col.val)=
      (execCandidate4 rest n right).val.mem "candidate_vmm" (row.val*12288+other.val) := by
  let a : Values Carrier .bf16 [n,2048] := fun (i,j,_) => (left.mem "input0" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048)))).read .bf16
  let b : Values Carrier .bf16 [2048,6144] := fun (i,j,_) => (left.mem "vmul" ((((j.val % 6144) * 2048) + (i.val % 2048)))).read .bf16
  let c : Values Carrier .bf16 [n,2048] := fun (i,j,_) => (right.mem "input0" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048)))).read .bf16
  let d : Values Carrier .bf16 [2048,12288] := fun (i,j,_) => (right.mem "candidate_vcat" ((((j.val % 12288) * 2048) + (i.val % 2048)))).read .bf16
  have dots := dot_column rest a b c d row col other sameLeft sameRight
  simp only [execOriginal3,execCandidate4]
  rw [matrix_point "vmm" _ _ row col,matrix_point "candidate_vmm" _ _ row other]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv]
  have words := congrArg (fun x=>Cell.mk .bf16 ((profile rest).cast none .fp32 .bf16 x)) dots
  simpa only [a,b,c,d,Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right] using words

#axiomsClean projection3

theorem projection4 (rest : Algebra Carrier) (n : Nat) (left right : State Carrier)
    (row : Fin n) (col : Fin 6144) (other : Fin 12288)
    (sameLeft : ∀ lane : Fin 2048,
      (left.mem "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048)))).read .bf16=
        (right.mem "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048)))).read .bf16)
    (sameRight : ∀ lane : Fin 2048,
      (left.mem "vmul_1" ((((col.val % 6144) * 2048) + (lane.val % 2048)))).read .bf16=
        (right.mem "candidate_vcat" ((((other.val % 12288) * 2048) + (lane.val % 2048)))).read .bf16) :
    (execOriginal4 rest n left).val.mem "vmm_1" (row.val*6144+col.val)=
      (execCandidate4 rest n right).val.mem "candidate_vmm" (row.val*12288+other.val) := by
  let a : Values Carrier .bf16 [n,2048] := fun (i,j,_) => (left.mem "input0" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048)))).read .bf16
  let b : Values Carrier .bf16 [2048,6144] := fun (i,j,_) => (left.mem "vmul_1" ((((j.val % 6144) * 2048) + (i.val % 2048)))).read .bf16
  let c : Values Carrier .bf16 [n,2048] := fun (i,j,_) => (right.mem "input0" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048)))).read .bf16
  let d : Values Carrier .bf16 [2048,12288] := fun (i,j,_) => (right.mem "candidate_vcat" ((((j.val % 12288) * 2048) + (i.val % 2048)))).read .bf16
  have dots := dot_column rest a b c d row col other sameLeft sameRight
  simp only [execOriginal4,execCandidate4]
  rw [matrix_point "vmm_1" _ _ row col,matrix_point "candidate_vmm" _ _ row other]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv]
  have words := congrArg (fun x=>Cell.mk .bf16 ((profile rest).cast none .fp32 .bf16 x)) dots
  simpa only [a,b,c,d,Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right] using words

#axiomsClean projection4

#axiomsClean concat_weight
end
end VeriTile.Triton.FP.MLPConcatFwd

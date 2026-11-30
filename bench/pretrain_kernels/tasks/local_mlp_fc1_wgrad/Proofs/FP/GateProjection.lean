import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Projection
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution03
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution13
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution14

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem dot_row (rest : Algebra Carrier) {rows extended count cols : Nat}
    (a : Values Carrier .bf16 [rows,count]) (b : Values Carrier .bf16 [count,cols])
    (c : Values Carrier .bf16 [extended,count]) (d : Values Carrier .bf16 [count,cols])
    (row : Fin rows) (other : Fin extended) (col : Fin cols)
    (sameA : ∀ i : Fin count, a (row,i,PUnit.unit)=c (other,i,PUnit.unit))
    (sameB : ∀ i : Fin count, b (i,col,PUnit.unit)=d (i,col,PUnit.unit)) :
    dot rest a b (row,col,PUnit.unit)=dot rest c d (other,col,PUnit.unit) := by
  let M := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
    (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest)
  let init := M.literal (some .fp32) .fp32 0
  let go (v w : Fin count → Carrier) (acc : Carrier) (i : Fin count) :=
    M.binary (some .fp32) .fp32 .add acc (M.binary (some .fp32) .fp32 .mul
      (M.cast (some .fp32) .bf16 .fp32 (v i)) (M.cast (some .fp32) .bf16 .fp32 (w i)))
  have sameLeft : (fun i : Fin count=>a (row,i,PUnit.unit))=fun i=>c (other,i,PUnit.unit) :=
    funext sameA
  have sameRight : (fun i : Fin count=>b (i,col,PUnit.unit))=fun i=>d (i,col,PUnit.unit) :=
    funext sameB
  change (List.finRange count).foldl (go (fun i=>a (row,i,PUnit.unit)) (fun i=>b (i,col,PUnit.unit))) init =
    (List.finRange count).foldl (go (fun i=>c (other,i,PUnit.unit)) (fun i=>d (i,col,PUnit.unit))) init
  rw [sameLeft,sameRight]

theorem concat_gate (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (token : Fin 256) (lane : Fin 6144) (inside : token.val*12288+lane.val<n) :
    ((execCandidate15 rest n s).val.mem "candidate_vcat_1" (token.val*12288+lane.val)).read .bf16 =
      (s.mem "candidate_vto_copy_5" (token.val*6144+lane.val)).read .bf16 := by
  have ht := token.isLt
  have hl := lane.isLt
  have pos : (token.val*12288+lane.val)%12288=lane.val := by omega
  have packedLane : (token.val*12288+lane.val)%6144=lane.val := by omega
  have row : (token.val*12288+lane.val)/12288=token.val := by omega
  have batch : (token.val*12288+lane.val)/1572864=token.val/128 := by omega
  have flat : (token.val/128)%2*786432+token.val%128*6144+lane.val=token.val*6144+lane.val := by omega
  simp only [execCandidate15]
  rw [PointwiseScratch.dense_at n "candidate_vcat_1" _ _ _ inside]
  simp only [cell_value,cast_same,ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,Nat.sub_zero,
    pos,row,batch,packedLane,Nat.mod_eq_of_lt hl,if_pos hl,flat]

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values in
/-- The lower half of the packed gradient tensor is the original gate projection. -/
theorem gate_gradient_dot (rest : Algebra Carrier) {rows extended : Nat}
    (left right : State Carrier) (i : Fin rows) (j : Fin extended) (col : Fin 2048)
    (sameLeft : ∀ token : Fin 256,
      (left.mem "vto_copy_4"
        (((token.val*6144+i.val)/786432)%2*786432+((token.val*6144+i.val)/6144)%128*6144+
          (token.val*6144+i.val)%6144)).read .bf16 =
      (right.mem "candidate_vcat_1"
        (((token.val*12288+j.val)/1572864)%2*1572864+((token.val*12288+j.val)/12288)%128*12288+
          (token.val*12288+j.val)%12288)).read .bf16)
    (sameRight : ∀ token : Fin 256,
      (left.mem "input0"
        (((token.val*2048+col.val)/262144)%2*262144+((token.val*2048+col.val)/2048)%128*2048+
          (token.val*2048+col.val)%2048)).read .bf16 =
      (right.mem "input0"
        (((token.val*2048+col.val)/262144)%2*262144+((token.val*2048+col.val)/2048)%128*2048+
          (token.val*2048+col.val)%2048)).read .bf16) :
    (execOriginal12 rest rows left).val.mem "vmm_4" (i.val*2048+col.val) =
      (execCandidate16 rest extended right).val.mem "candidate_vmm_3" (j.val*2048+col.val) := by
  simp only [execOriginal12,execCandidate16]
  rw [matrix_point,matrix_point]
  simp only [cast_same,ofFloat,toFloat,id_eq,integralMod,integralFloorDiv]
  congr 2
  refine dot_row rest _ _ _ _ i j col ?_ ?_
  · intro token
    simpa only [Nat.mul_add_mod_self_right] using sameLeft token
  · intro token
    simpa only [Nat.mul_add_mod_self_right] using sameRight token

#axiomsClean concat_gate
#axiomsClean gate_gradient_dot
end
end VeriTile.Triton.FP.MLPBackwardFC1

import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Stages
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem pair0_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original0Execution M left).val.mem "vto_copy" i.val=
      (candidate0Execution M right).val.mem "candidate_vto_copy" i.val := by
  have bound : i.val+0<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+0,bound⟩
  simp only [original0Execution,candidate0Execution]
  rw [dense_at 512 "vto_copy" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair0_same

theorem pair0_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original0.surfaceBody left=some lout)
    (re : run (model M) candidate0.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy" i.val=rout.mem "candidate_vto_copy" i.val := by
  have el : lout=(original0Execution M left).val := Option.some.inj (le.symm.trans (original0Execution M left).property)
  have er : rout=(candidate0Execution M right).val := Option.some.inj (re.symm.trans (candidate0Execution M right).property)
  rw [el,er]
  exact pair0_same M left right h0 i
#axiomsClean pair0_same_run

theorem pair1_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy" i.val=right.mem "candidate_vto_copy" i.val)
    (i : Fin 1) :
    (original1Execution M left).val.mem "vlinalg_vector_norm" i.val=
      (candidate32Execution M right).val.mem "candidate_vlinalg_vector_norm" i.val := by
  simp only [original1Execution,candidate32Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm",singleton_scatter_zero "candidate_vlinalg_vector_norm"]
  rw [dense_at 1 "vlinalg_vector_norm" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair1_same

theorem pair1_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original1.surfaceBody left=some lout)
    (re : run (model M) candidate32.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy" i.val=right.mem "candidate_vto_copy" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm" i.val=rout.mem "candidate_vlinalg_vector_norm" i.val := by
  have el : lout=(original1Execution M left).val := Option.some.inj (le.symm.trans (original1Execution M left).property)
  have er : rout=(candidate32Execution M right).val := Option.some.inj (re.symm.trans (candidate32Execution M right).property)
  rw [el,er]
  exact pair1_same M left right h0 i
#axiomsClean pair1_same_run

theorem pair2_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original2Execution M left).val.mem "vto_copy_1" i.val=
      (candidate1Execution M right).val.mem "candidate_vto_copy_1" i.val := by
  have bound : i.val+512<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+512,bound⟩
  simp only [original2Execution,candidate1Execution]
  rw [dense_at 512 "vto_copy_1" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_1" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair2_same

theorem pair2_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original2.surfaceBody left=some lout)
    (re : run (model M) candidate1.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_1" i.val=rout.mem "candidate_vto_copy_1" i.val := by
  have el : lout=(original2Execution M left).val := Option.some.inj (le.symm.trans (original2Execution M left).property)
  have er : rout=(candidate1Execution M right).val := Option.some.inj (re.symm.trans (candidate1Execution M right).property)
  rw [el,er]
  exact pair2_same M left right h0 i
#axiomsClean pair2_same_run

theorem pair3_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_1" i.val=right.mem "candidate_vto_copy_1" i.val)
    (i : Fin 1) :
    (original3Execution M left).val.mem "vlinalg_vector_norm_1" i.val=
      (candidate33Execution M right).val.mem "candidate_vlinalg_vector_norm_1" i.val := by
  simp only [original3Execution,candidate33Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_1",singleton_scatter_zero "candidate_vlinalg_vector_norm_1"]
  rw [dense_at 1 "vlinalg_vector_norm_1" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_1" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair3_same

theorem pair3_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original3.surfaceBody left=some lout)
    (re : run (model M) candidate33.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_1" i.val=right.mem "candidate_vto_copy_1" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_1" i.val=rout.mem "candidate_vlinalg_vector_norm_1" i.val := by
  have el : lout=(original3Execution M left).val := Option.some.inj (le.symm.trans (original3Execution M left).property)
  have er : rout=(candidate33Execution M right).val := Option.some.inj (re.symm.trans (candidate33Execution M right).property)
  rw [el,er]
  exact pair3_same M left right h0 i
#axiomsClean pair3_same_run

theorem pair4_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original4Execution M left).val.mem "vto_copy_2" i.val=
      (candidate2Execution M right).val.mem "candidate_vto_copy_2" i.val := by
  have bound : i.val+1024<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+1024,bound⟩
  simp only [original4Execution,candidate2Execution]
  rw [dense_at 512 "vto_copy_2" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_2" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair4_same

theorem pair4_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original4.surfaceBody left=some lout)
    (re : run (model M) candidate2.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_2" i.val=rout.mem "candidate_vto_copy_2" i.val := by
  have el : lout=(original4Execution M left).val := Option.some.inj (le.symm.trans (original4Execution M left).property)
  have er : rout=(candidate2Execution M right).val := Option.some.inj (re.symm.trans (candidate2Execution M right).property)
  rw [el,er]
  exact pair4_same M left right h0 i
#axiomsClean pair4_same_run

theorem pair5_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_2" i.val=right.mem "candidate_vto_copy_2" i.val)
    (i : Fin 1) :
    (original5Execution M left).val.mem "vlinalg_vector_norm_2" i.val=
      (candidate34Execution M right).val.mem "candidate_vlinalg_vector_norm_2" i.val := by
  simp only [original5Execution,candidate34Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_2",singleton_scatter_zero "candidate_vlinalg_vector_norm_2"]
  rw [dense_at 1 "vlinalg_vector_norm_2" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_2" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair5_same

theorem pair5_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original5.surfaceBody left=some lout)
    (re : run (model M) candidate34.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_2" i.val=right.mem "candidate_vto_copy_2" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_2" i.val=rout.mem "candidate_vlinalg_vector_norm_2" i.val := by
  have el : lout=(original5Execution M left).val := Option.some.inj (le.symm.trans (original5Execution M left).property)
  have er : rout=(candidate34Execution M right).val := Option.some.inj (re.symm.trans (candidate34Execution M right).property)
  rw [el,er]
  exact pair5_same M left right h0 i
#axiomsClean pair5_same_run

theorem pair6_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original6Execution M left).val.mem "vto_copy_3" i.val=
      (candidate3Execution M right).val.mem "candidate_vto_copy_3" i.val := by
  have bound : i.val+1536<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+1536,bound⟩
  simp only [original6Execution,candidate3Execution]
  rw [dense_at 512 "vto_copy_3" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_3" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair6_same

theorem pair6_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original6.surfaceBody left=some lout)
    (re : run (model M) candidate3.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_3" i.val=rout.mem "candidate_vto_copy_3" i.val := by
  have el : lout=(original6Execution M left).val := Option.some.inj (le.symm.trans (original6Execution M left).property)
  have er : rout=(candidate3Execution M right).val := Option.some.inj (re.symm.trans (candidate3Execution M right).property)
  rw [el,er]
  exact pair6_same M left right h0 i
#axiomsClean pair6_same_run

theorem pair7_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_3" i.val=right.mem "candidate_vto_copy_3" i.val)
    (i : Fin 1) :
    (original7Execution M left).val.mem "vlinalg_vector_norm_3" i.val=
      (candidate35Execution M right).val.mem "candidate_vlinalg_vector_norm_3" i.val := by
  simp only [original7Execution,candidate35Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_3",singleton_scatter_zero "candidate_vlinalg_vector_norm_3"]
  rw [dense_at 1 "vlinalg_vector_norm_3" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_3" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair7_same

theorem pair7_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original7.surfaceBody left=some lout)
    (re : run (model M) candidate35.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_3" i.val=right.mem "candidate_vto_copy_3" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_3" i.val=rout.mem "candidate_vlinalg_vector_norm_3" i.val := by
  have el : lout=(original7Execution M left).val := Option.some.inj (le.symm.trans (original7Execution M left).property)
  have er : rout=(candidate35Execution M right).val := Option.some.inj (re.symm.trans (candidate35Execution M right).property)
  rw [el,er]
  exact pair7_same M left right h0 i
#axiomsClean pair7_same_run

theorem pair8_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original8Execution M left).val.mem "vto_copy_4" i.val=
      (candidate4Execution M right).val.mem "candidate_vto_copy_4" i.val := by
  have bound : i.val+2048<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+2048,bound⟩
  simp only [original8Execution,candidate4Execution]
  rw [dense_at 512 "vto_copy_4" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_4" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair8_same

theorem pair8_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original8.surfaceBody left=some lout)
    (re : run (model M) candidate4.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_4" i.val=rout.mem "candidate_vto_copy_4" i.val := by
  have el : lout=(original8Execution M left).val := Option.some.inj (le.symm.trans (original8Execution M left).property)
  have er : rout=(candidate4Execution M right).val := Option.some.inj (re.symm.trans (candidate4Execution M right).property)
  rw [el,er]
  exact pair8_same M left right h0 i
#axiomsClean pair8_same_run

theorem pair9_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_4" i.val=right.mem "candidate_vto_copy_4" i.val)
    (i : Fin 1) :
    (original9Execution M left).val.mem "vlinalg_vector_norm_4" i.val=
      (candidate36Execution M right).val.mem "candidate_vlinalg_vector_norm_4" i.val := by
  simp only [original9Execution,candidate36Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_4",singleton_scatter_zero "candidate_vlinalg_vector_norm_4"]
  rw [dense_at 1 "vlinalg_vector_norm_4" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_4" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair9_same

theorem pair9_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original9.surfaceBody left=some lout)
    (re : run (model M) candidate36.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_4" i.val=right.mem "candidate_vto_copy_4" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_4" i.val=rout.mem "candidate_vlinalg_vector_norm_4" i.val := by
  have el : lout=(original9Execution M left).val := Option.some.inj (le.symm.trans (original9Execution M left).property)
  have er : rout=(candidate36Execution M right).val := Option.some.inj (re.symm.trans (candidate36Execution M right).property)
  rw [el,er]
  exact pair9_same M left right h0 i
#axiomsClean pair9_same_run

theorem pair10_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original10Execution M left).val.mem "vto_copy_5" i.val=
      (candidate5Execution M right).val.mem "candidate_vto_copy_5" i.val := by
  have bound : i.val+2560<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+2560,bound⟩
  simp only [original10Execution,candidate5Execution]
  rw [dense_at 512 "vto_copy_5" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_5" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair10_same

theorem pair10_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original10.surfaceBody left=some lout)
    (re : run (model M) candidate5.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_5" i.val=rout.mem "candidate_vto_copy_5" i.val := by
  have el : lout=(original10Execution M left).val := Option.some.inj (le.symm.trans (original10Execution M left).property)
  have er : rout=(candidate5Execution M right).val := Option.some.inj (re.symm.trans (candidate5Execution M right).property)
  rw [el,er]
  exact pair10_same M left right h0 i
#axiomsClean pair10_same_run

theorem pair11_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_5" i.val=right.mem "candidate_vto_copy_5" i.val)
    (i : Fin 1) :
    (original11Execution M left).val.mem "vlinalg_vector_norm_5" i.val=
      (candidate37Execution M right).val.mem "candidate_vlinalg_vector_norm_5" i.val := by
  simp only [original11Execution,candidate37Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_5",singleton_scatter_zero "candidate_vlinalg_vector_norm_5"]
  rw [dense_at 1 "vlinalg_vector_norm_5" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_5" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair11_same

theorem pair11_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original11.surfaceBody left=some lout)
    (re : run (model M) candidate37.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_5" i.val=right.mem "candidate_vto_copy_5" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_5" i.val=rout.mem "candidate_vlinalg_vector_norm_5" i.val := by
  have el : lout=(original11Execution M left).val := Option.some.inj (le.symm.trans (original11Execution M left).property)
  have er : rout=(candidate37Execution M right).val := Option.some.inj (re.symm.trans (candidate37Execution M right).property)
  rw [el,er]
  exact pair11_same M left right h0 i
#axiomsClean pair11_same_run

theorem pair12_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original12Execution M left).val.mem "vto_copy_6" i.val=
      (candidate6Execution M right).val.mem "candidate_vto_copy_6" i.val := by
  have bound : i.val+3072<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+3072,bound⟩
  simp only [original12Execution,candidate6Execution]
  rw [dense_at 512 "vto_copy_6" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_6" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair12_same

theorem pair12_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original12.surfaceBody left=some lout)
    (re : run (model M) candidate6.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_6" i.val=rout.mem "candidate_vto_copy_6" i.val := by
  have el : lout=(original12Execution M left).val := Option.some.inj (le.symm.trans (original12Execution M left).property)
  have er : rout=(candidate6Execution M right).val := Option.some.inj (re.symm.trans (candidate6Execution M right).property)
  rw [el,er]
  exact pair12_same M left right h0 i
#axiomsClean pair12_same_run

theorem pair13_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_6" i.val=right.mem "candidate_vto_copy_6" i.val)
    (i : Fin 1) :
    (original13Execution M left).val.mem "vlinalg_vector_norm_6" i.val=
      (candidate38Execution M right).val.mem "candidate_vlinalg_vector_norm_6" i.val := by
  simp only [original13Execution,candidate38Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_6",singleton_scatter_zero "candidate_vlinalg_vector_norm_6"]
  rw [dense_at 1 "vlinalg_vector_norm_6" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_6" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair13_same

theorem pair13_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original13.surfaceBody left=some lout)
    (re : run (model M) candidate38.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_6" i.val=right.mem "candidate_vto_copy_6" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_6" i.val=rout.mem "candidate_vlinalg_vector_norm_6" i.val := by
  have el : lout=(original13Execution M left).val := Option.some.inj (le.symm.trans (original13Execution M left).property)
  have er : rout=(candidate38Execution M right).val := Option.some.inj (re.symm.trans (candidate38Execution M right).property)
  rw [el,er]
  exact pair13_same M left right h0 i
#axiomsClean pair13_same_run

theorem pair14_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original14Execution M left).val.mem "vto_copy_7" i.val=
      (candidate7Execution M right).val.mem "candidate_vto_copy_7" i.val := by
  have bound : i.val+3584<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+3584,bound⟩
  simp only [original14Execution,candidate7Execution]
  rw [dense_at 512 "vto_copy_7" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_7" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair14_same

theorem pair14_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original14.surfaceBody left=some lout)
    (re : run (model M) candidate7.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_7" i.val=rout.mem "candidate_vto_copy_7" i.val := by
  have el : lout=(original14Execution M left).val := Option.some.inj (le.symm.trans (original14Execution M left).property)
  have er : rout=(candidate7Execution M right).val := Option.some.inj (re.symm.trans (candidate7Execution M right).property)
  rw [el,er]
  exact pair14_same M left right h0 i
#axiomsClean pair14_same_run

theorem pair15_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_7" i.val=right.mem "candidate_vto_copy_7" i.val)
    (i : Fin 1) :
    (original15Execution M left).val.mem "vlinalg_vector_norm_7" i.val=
      (candidate39Execution M right).val.mem "candidate_vlinalg_vector_norm_7" i.val := by
  simp only [original15Execution,candidate39Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_7",singleton_scatter_zero "candidate_vlinalg_vector_norm_7"]
  rw [dense_at 1 "vlinalg_vector_norm_7" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_7" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair15_same

theorem pair15_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original15.surfaceBody left=some lout)
    (re : run (model M) candidate39.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_7" i.val=right.mem "candidate_vto_copy_7" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_7" i.val=rout.mem "candidate_vlinalg_vector_norm_7" i.val := by
  have el : lout=(original15Execution M left).val := Option.some.inj (le.symm.trans (original15Execution M left).property)
  have er : rout=(candidate39Execution M right).val := Option.some.inj (re.symm.trans (candidate39Execution M right).property)
  rw [el,er]
  exact pair15_same M left right h0 i
#axiomsClean pair15_same_run

theorem pair16_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original16Execution M left).val.mem "vto_copy_8" i.val=
      (candidate8Execution M right).val.mem "candidate_vto_copy_8" i.val := by
  have bound : i.val+4096<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+4096,bound⟩
  simp only [original16Execution,candidate8Execution]
  rw [dense_at 512 "vto_copy_8" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_8" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair16_same

theorem pair16_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original16.surfaceBody left=some lout)
    (re : run (model M) candidate8.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_8" i.val=rout.mem "candidate_vto_copy_8" i.val := by
  have el : lout=(original16Execution M left).val := Option.some.inj (le.symm.trans (original16Execution M left).property)
  have er : rout=(candidate8Execution M right).val := Option.some.inj (re.symm.trans (candidate8Execution M right).property)
  rw [el,er]
  exact pair16_same M left right h0 i
#axiomsClean pair16_same_run

theorem pair17_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_8" i.val=right.mem "candidate_vto_copy_8" i.val)
    (i : Fin 1) :
    (original17Execution M left).val.mem "vlinalg_vector_norm_8" i.val=
      (candidate40Execution M right).val.mem "candidate_vlinalg_vector_norm_8" i.val := by
  simp only [original17Execution,candidate40Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_8",singleton_scatter_zero "candidate_vlinalg_vector_norm_8"]
  rw [dense_at 1 "vlinalg_vector_norm_8" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_8" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair17_same

theorem pair17_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original17.surfaceBody left=some lout)
    (re : run (model M) candidate40.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_8" i.val=right.mem "candidate_vto_copy_8" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_8" i.val=rout.mem "candidate_vlinalg_vector_norm_8" i.val := by
  have el : lout=(original17Execution M left).val := Option.some.inj (le.symm.trans (original17Execution M left).property)
  have er : rout=(candidate40Execution M right).val := Option.some.inj (re.symm.trans (candidate40Execution M right).property)
  rw [el,er]
  exact pair17_same M left right h0 i
#axiomsClean pair17_same_run

theorem pair18_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original18Execution M left).val.mem "vto_copy_9" i.val=
      (candidate9Execution M right).val.mem "candidate_vto_copy_9" i.val := by
  have bound : i.val+4608<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+4608,bound⟩
  simp only [original18Execution,candidate9Execution]
  rw [dense_at 512 "vto_copy_9" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_9" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair18_same

theorem pair18_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original18.surfaceBody left=some lout)
    (re : run (model M) candidate9.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_9" i.val=rout.mem "candidate_vto_copy_9" i.val := by
  have el : lout=(original18Execution M left).val := Option.some.inj (le.symm.trans (original18Execution M left).property)
  have er : rout=(candidate9Execution M right).val := Option.some.inj (re.symm.trans (candidate9Execution M right).property)
  rw [el,er]
  exact pair18_same M left right h0 i
#axiomsClean pair18_same_run

theorem pair19_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_9" i.val=right.mem "candidate_vto_copy_9" i.val)
    (i : Fin 1) :
    (original19Execution M left).val.mem "vlinalg_vector_norm_9" i.val=
      (candidate41Execution M right).val.mem "candidate_vlinalg_vector_norm_9" i.val := by
  simp only [original19Execution,candidate41Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_9",singleton_scatter_zero "candidate_vlinalg_vector_norm_9"]
  rw [dense_at 1 "vlinalg_vector_norm_9" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_9" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair19_same

theorem pair19_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original19.surfaceBody left=some lout)
    (re : run (model M) candidate41.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_9" i.val=right.mem "candidate_vto_copy_9" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_9" i.val=rout.mem "candidate_vlinalg_vector_norm_9" i.val := by
  have el : lout=(original19Execution M left).val := Option.some.inj (le.symm.trans (original19Execution M left).property)
  have er : rout=(candidate41Execution M right).val := Option.some.inj (re.symm.trans (candidate41Execution M right).property)
  rw [el,er]
  exact pair19_same M left right h0 i
#axiomsClean pair19_same_run

theorem pair20_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original20Execution M left).val.mem "vto_copy_10" i.val=
      (candidate10Execution M right).val.mem "candidate_vto_copy_10" i.val := by
  have bound : i.val+5120<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+5120,bound⟩
  simp only [original20Execution,candidate10Execution]
  rw [dense_at 512 "vto_copy_10" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_10" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair20_same

theorem pair20_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original20.surfaceBody left=some lout)
    (re : run (model M) candidate10.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_10" i.val=rout.mem "candidate_vto_copy_10" i.val := by
  have el : lout=(original20Execution M left).val := Option.some.inj (le.symm.trans (original20Execution M left).property)
  have er : rout=(candidate10Execution M right).val := Option.some.inj (re.symm.trans (candidate10Execution M right).property)
  rw [el,er]
  exact pair20_same M left right h0 i
#axiomsClean pair20_same_run

theorem pair21_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_10" i.val=right.mem "candidate_vto_copy_10" i.val)
    (i : Fin 1) :
    (original21Execution M left).val.mem "vlinalg_vector_norm_10" i.val=
      (candidate42Execution M right).val.mem "candidate_vlinalg_vector_norm_10" i.val := by
  simp only [original21Execution,candidate42Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_10",singleton_scatter_zero "candidate_vlinalg_vector_norm_10"]
  rw [dense_at 1 "vlinalg_vector_norm_10" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_10" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair21_same

theorem pair21_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original21.surfaceBody left=some lout)
    (re : run (model M) candidate42.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_10" i.val=right.mem "candidate_vto_copy_10" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_10" i.val=rout.mem "candidate_vlinalg_vector_norm_10" i.val := by
  have el : lout=(original21Execution M left).val := Option.some.inj (le.symm.trans (original21Execution M left).property)
  have er : rout=(candidate42Execution M right).val := Option.some.inj (re.symm.trans (candidate42Execution M right).property)
  rw [el,er]
  exact pair21_same M left right h0 i
#axiomsClean pair21_same_run

theorem pair22_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original22Execution M left).val.mem "vto_copy_11" i.val=
      (candidate11Execution M right).val.mem "candidate_vto_copy_11" i.val := by
  have bound : i.val+5632<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+5632,bound⟩
  simp only [original22Execution,candidate11Execution]
  rw [dense_at 512 "vto_copy_11" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_11" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair22_same

theorem pair22_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original22.surfaceBody left=some lout)
    (re : run (model M) candidate11.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_11" i.val=rout.mem "candidate_vto_copy_11" i.val := by
  have el : lout=(original22Execution M left).val := Option.some.inj (le.symm.trans (original22Execution M left).property)
  have er : rout=(candidate11Execution M right).val := Option.some.inj (re.symm.trans (candidate11Execution M right).property)
  rw [el,er]
  exact pair22_same M left right h0 i
#axiomsClean pair22_same_run

theorem pair23_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_11" i.val=right.mem "candidate_vto_copy_11" i.val)
    (i : Fin 1) :
    (original23Execution M left).val.mem "vlinalg_vector_norm_11" i.val=
      (candidate43Execution M right).val.mem "candidate_vlinalg_vector_norm_11" i.val := by
  simp only [original23Execution,candidate43Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_11",singleton_scatter_zero "candidate_vlinalg_vector_norm_11"]
  rw [dense_at 1 "vlinalg_vector_norm_11" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_11" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair23_same

theorem pair23_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original23.surfaceBody left=some lout)
    (re : run (model M) candidate43.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_11" i.val=right.mem "candidate_vto_copy_11" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_11" i.val=rout.mem "candidate_vlinalg_vector_norm_11" i.val := by
  have el : lout=(original23Execution M left).val := Option.some.inj (le.symm.trans (original23Execution M left).property)
  have er : rout=(candidate43Execution M right).val := Option.some.inj (re.symm.trans (candidate43Execution M right).property)
  rw [el,er]
  exact pair23_same M left right h0 i
#axiomsClean pair23_same_run

theorem pair24_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original24Execution M left).val.mem "vto_copy_12" i.val=
      (candidate12Execution M right).val.mem "candidate_vto_copy_12" i.val := by
  have bound : i.val+6144<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+6144,bound⟩
  simp only [original24Execution,candidate12Execution]
  rw [dense_at 512 "vto_copy_12" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_12" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair24_same

theorem pair24_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original24.surfaceBody left=some lout)
    (re : run (model M) candidate12.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_12" i.val=rout.mem "candidate_vto_copy_12" i.val := by
  have el : lout=(original24Execution M left).val := Option.some.inj (le.symm.trans (original24Execution M left).property)
  have er : rout=(candidate12Execution M right).val := Option.some.inj (re.symm.trans (candidate12Execution M right).property)
  rw [el,er]
  exact pair24_same M left right h0 i
#axiomsClean pair24_same_run

theorem pair25_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_12" i.val=right.mem "candidate_vto_copy_12" i.val)
    (i : Fin 1) :
    (original25Execution M left).val.mem "vlinalg_vector_norm_12" i.val=
      (candidate44Execution M right).val.mem "candidate_vlinalg_vector_norm_12" i.val := by
  simp only [original25Execution,candidate44Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_12",singleton_scatter_zero "candidate_vlinalg_vector_norm_12"]
  rw [dense_at 1 "vlinalg_vector_norm_12" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_12" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair25_same

theorem pair25_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original25.surfaceBody left=some lout)
    (re : run (model M) candidate44.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_12" i.val=right.mem "candidate_vto_copy_12" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_12" i.val=rout.mem "candidate_vlinalg_vector_norm_12" i.val := by
  have el : lout=(original25Execution M left).val := Option.some.inj (le.symm.trans (original25Execution M left).property)
  have er : rout=(candidate44Execution M right).val := Option.some.inj (re.symm.trans (candidate44Execution M right).property)
  rw [el,er]
  exact pair25_same M left right h0 i
#axiomsClean pair25_same_run

theorem pair26_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original26Execution M left).val.mem "vto_copy_13" i.val=
      (candidate13Execution M right).val.mem "candidate_vto_copy_13" i.val := by
  have bound : i.val+6656<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+6656,bound⟩
  simp only [original26Execution,candidate13Execution]
  rw [dense_at 512 "vto_copy_13" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_13" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair26_same

theorem pair26_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original26.surfaceBody left=some lout)
    (re : run (model M) candidate13.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_13" i.val=rout.mem "candidate_vto_copy_13" i.val := by
  have el : lout=(original26Execution M left).val := Option.some.inj (le.symm.trans (original26Execution M left).property)
  have er : rout=(candidate13Execution M right).val := Option.some.inj (re.symm.trans (candidate13Execution M right).property)
  rw [el,er]
  exact pair26_same M left right h0 i
#axiomsClean pair26_same_run

theorem pair27_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_13" i.val=right.mem "candidate_vto_copy_13" i.val)
    (i : Fin 1) :
    (original27Execution M left).val.mem "vlinalg_vector_norm_13" i.val=
      (candidate45Execution M right).val.mem "candidate_vlinalg_vector_norm_13" i.val := by
  simp only [original27Execution,candidate45Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_13",singleton_scatter_zero "candidate_vlinalg_vector_norm_13"]
  rw [dense_at 1 "vlinalg_vector_norm_13" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_13" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair27_same

theorem pair27_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original27.surfaceBody left=some lout)
    (re : run (model M) candidate45.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_13" i.val=right.mem "candidate_vto_copy_13" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_13" i.val=rout.mem "candidate_vlinalg_vector_norm_13" i.val := by
  have el : lout=(original27Execution M left).val := Option.some.inj (le.symm.trans (original27Execution M left).property)
  have er : rout=(candidate45Execution M right).val := Option.some.inj (re.symm.trans (candidate45Execution M right).property)
  rw [el,er]
  exact pair27_same M left right h0 i
#axiomsClean pair27_same_run

theorem pair28_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original28Execution M left).val.mem "vto_copy_14" i.val=
      (candidate14Execution M right).val.mem "candidate_vto_copy_14" i.val := by
  have bound : i.val+7168<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+7168,bound⟩
  simp only [original28Execution,candidate14Execution]
  rw [dense_at 512 "vto_copy_14" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_14" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair28_same

theorem pair28_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original28.surfaceBody left=some lout)
    (re : run (model M) candidate14.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_14" i.val=rout.mem "candidate_vto_copy_14" i.val := by
  have el : lout=(original28Execution M left).val := Option.some.inj (le.symm.trans (original28Execution M left).property)
  have er : rout=(candidate14Execution M right).val := Option.some.inj (re.symm.trans (candidate14Execution M right).property)
  rw [el,er]
  exact pair28_same M left right h0 i
#axiomsClean pair28_same_run

theorem pair29_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_14" i.val=right.mem "candidate_vto_copy_14" i.val)
    (i : Fin 1) :
    (original29Execution M left).val.mem "vlinalg_vector_norm_14" i.val=
      (candidate46Execution M right).val.mem "candidate_vlinalg_vector_norm_14" i.val := by
  simp only [original29Execution,candidate46Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_14",singleton_scatter_zero "candidate_vlinalg_vector_norm_14"]
  rw [dense_at 1 "vlinalg_vector_norm_14" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_14" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair29_same

theorem pair29_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original29.surfaceBody left=some lout)
    (re : run (model M) candidate46.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_14" i.val=right.mem "candidate_vto_copy_14" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_14" i.val=rout.mem "candidate_vlinalg_vector_norm_14" i.val := by
  have el : lout=(original29Execution M left).val := Option.some.inj (le.symm.trans (original29Execution M left).property)
  have er : rout=(candidate46Execution M right).val := Option.some.inj (re.symm.trans (candidate46Execution M right).property)
  rw [el,er]
  exact pair29_same M left right h0 i
#axiomsClean pair29_same_run

theorem pair30_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original30Execution M left).val.mem "vto_copy_15" i.val=
      (candidate15Execution M right).val.mem "candidate_vto_copy_15" i.val := by
  have bound : i.val+7680<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+7680,bound⟩
  simp only [original30Execution,candidate15Execution]
  rw [dense_at 512 "vto_copy_15" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_15" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair30_same

theorem pair30_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original30.surfaceBody left=some lout)
    (re : run (model M) candidate15.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_15" i.val=rout.mem "candidate_vto_copy_15" i.val := by
  have el : lout=(original30Execution M left).val := Option.some.inj (le.symm.trans (original30Execution M left).property)
  have er : rout=(candidate15Execution M right).val := Option.some.inj (re.symm.trans (candidate15Execution M right).property)
  rw [el,er]
  exact pair30_same M left right h0 i
#axiomsClean pair30_same_run

theorem pair31_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_15" i.val=right.mem "candidate_vto_copy_15" i.val)
    (i : Fin 1) :
    (original31Execution M left).val.mem "vlinalg_vector_norm_15" i.val=
      (candidate47Execution M right).val.mem "candidate_vlinalg_vector_norm_15" i.val := by
  simp only [original31Execution,candidate47Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_15",singleton_scatter_zero "candidate_vlinalg_vector_norm_15"]
  rw [dense_at 1 "vlinalg_vector_norm_15" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_15" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair31_same

theorem pair31_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original31.surfaceBody left=some lout)
    (re : run (model M) candidate47.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_15" i.val=right.mem "candidate_vto_copy_15" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_15" i.val=rout.mem "candidate_vlinalg_vector_norm_15" i.val := by
  have el : lout=(original31Execution M left).val := Option.some.inj (le.symm.trans (original31Execution M left).property)
  have er : rout=(candidate47Execution M right).val := Option.some.inj (re.symm.trans (candidate47Execution M right).property)
  rw [el,er]
  exact pair31_same M left right h0 i
#axiomsClean pair31_same_run

theorem pair32_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original32Execution M left).val.mem "vto_copy_16" i.val=
      (candidate16Execution M right).val.mem "candidate_vto_copy_16" i.val := by
  have bound : i.val+8192<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+8192,bound⟩
  simp only [original32Execution,candidate16Execution]
  rw [dense_at 512 "vto_copy_16" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_16" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair32_same

theorem pair32_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original32.surfaceBody left=some lout)
    (re : run (model M) candidate16.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_16" i.val=rout.mem "candidate_vto_copy_16" i.val := by
  have el : lout=(original32Execution M left).val := Option.some.inj (le.symm.trans (original32Execution M left).property)
  have er : rout=(candidate16Execution M right).val := Option.some.inj (re.symm.trans (candidate16Execution M right).property)
  rw [el,er]
  exact pair32_same M left right h0 i
#axiomsClean pair32_same_run

theorem pair33_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_16" i.val=right.mem "candidate_vto_copy_16" i.val)
    (i : Fin 1) :
    (original33Execution M left).val.mem "vlinalg_vector_norm_16" i.val=
      (candidate48Execution M right).val.mem "candidate_vlinalg_vector_norm_16" i.val := by
  simp only [original33Execution,candidate48Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_16",singleton_scatter_zero "candidate_vlinalg_vector_norm_16"]
  rw [dense_at 1 "vlinalg_vector_norm_16" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_16" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair33_same

theorem pair33_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original33.surfaceBody left=some lout)
    (re : run (model M) candidate48.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_16" i.val=right.mem "candidate_vto_copy_16" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_16" i.val=rout.mem "candidate_vlinalg_vector_norm_16" i.val := by
  have el : lout=(original33Execution M left).val := Option.some.inj (le.symm.trans (original33Execution M left).property)
  have er : rout=(candidate48Execution M right).val := Option.some.inj (re.symm.trans (candidate48Execution M right).property)
  rw [el,er]
  exact pair33_same M left right h0 i
#axiomsClean pair33_same_run

theorem pair34_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original34Execution M left).val.mem "vto_copy_17" i.val=
      (candidate17Execution M right).val.mem "candidate_vto_copy_17" i.val := by
  have bound : i.val+8704<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+8704,bound⟩
  simp only [original34Execution,candidate17Execution]
  rw [dense_at 512 "vto_copy_17" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_17" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair34_same

theorem pair34_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original34.surfaceBody left=some lout)
    (re : run (model M) candidate17.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_17" i.val=rout.mem "candidate_vto_copy_17" i.val := by
  have el : lout=(original34Execution M left).val := Option.some.inj (le.symm.trans (original34Execution M left).property)
  have er : rout=(candidate17Execution M right).val := Option.some.inj (re.symm.trans (candidate17Execution M right).property)
  rw [el,er]
  exact pair34_same M left right h0 i
#axiomsClean pair34_same_run

theorem pair35_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_17" i.val=right.mem "candidate_vto_copy_17" i.val)
    (i : Fin 1) :
    (original35Execution M left).val.mem "vlinalg_vector_norm_17" i.val=
      (candidate49Execution M right).val.mem "candidate_vlinalg_vector_norm_17" i.val := by
  simp only [original35Execution,candidate49Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_17",singleton_scatter_zero "candidate_vlinalg_vector_norm_17"]
  rw [dense_at 1 "vlinalg_vector_norm_17" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_17" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair35_same

theorem pair35_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original35.surfaceBody left=some lout)
    (re : run (model M) candidate49.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_17" i.val=right.mem "candidate_vto_copy_17" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_17" i.val=rout.mem "candidate_vlinalg_vector_norm_17" i.val := by
  have el : lout=(original35Execution M left).val := Option.some.inj (le.symm.trans (original35Execution M left).property)
  have er : rout=(candidate49Execution M right).val := Option.some.inj (re.symm.trans (candidate49Execution M right).property)
  rw [el,er]
  exact pair35_same M left right h0 i
#axiomsClean pair35_same_run

theorem pair36_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original36Execution M left).val.mem "vto_copy_18" i.val=
      (candidate18Execution M right).val.mem "candidate_vto_copy_18" i.val := by
  have bound : i.val+9216<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+9216,bound⟩
  simp only [original36Execution,candidate18Execution]
  rw [dense_at 512 "vto_copy_18" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_18" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair36_same

theorem pair36_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original36.surfaceBody left=some lout)
    (re : run (model M) candidate18.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_18" i.val=rout.mem "candidate_vto_copy_18" i.val := by
  have el : lout=(original36Execution M left).val := Option.some.inj (le.symm.trans (original36Execution M left).property)
  have er : rout=(candidate18Execution M right).val := Option.some.inj (re.symm.trans (candidate18Execution M right).property)
  rw [el,er]
  exact pair36_same M left right h0 i
#axiomsClean pair36_same_run

theorem pair37_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_18" i.val=right.mem "candidate_vto_copy_18" i.val)
    (i : Fin 1) :
    (original37Execution M left).val.mem "vlinalg_vector_norm_18" i.val=
      (candidate50Execution M right).val.mem "candidate_vlinalg_vector_norm_18" i.val := by
  simp only [original37Execution,candidate50Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_18",singleton_scatter_zero "candidate_vlinalg_vector_norm_18"]
  rw [dense_at 1 "vlinalg_vector_norm_18" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_18" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair37_same

theorem pair37_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original37.surfaceBody left=some lout)
    (re : run (model M) candidate50.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_18" i.val=right.mem "candidate_vto_copy_18" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_18" i.val=rout.mem "candidate_vlinalg_vector_norm_18" i.val := by
  have el : lout=(original37Execution M left).val := Option.some.inj (le.symm.trans (original37Execution M left).property)
  have er : rout=(candidate50Execution M right).val := Option.some.inj (re.symm.trans (candidate50Execution M right).property)
  rw [el,er]
  exact pair37_same M left right h0 i
#axiomsClean pair37_same_run

theorem pair38_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original38Execution M left).val.mem "vto_copy_19" i.val=
      (candidate19Execution M right).val.mem "candidate_vto_copy_19" i.val := by
  have bound : i.val+9728<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+9728,bound⟩
  simp only [original38Execution,candidate19Execution]
  rw [dense_at 512 "vto_copy_19" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_19" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair38_same

theorem pair38_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original38.surfaceBody left=some lout)
    (re : run (model M) candidate19.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_19" i.val=rout.mem "candidate_vto_copy_19" i.val := by
  have el : lout=(original38Execution M left).val := Option.some.inj (le.symm.trans (original38Execution M left).property)
  have er : rout=(candidate19Execution M right).val := Option.some.inj (re.symm.trans (candidate19Execution M right).property)
  rw [el,er]
  exact pair38_same M left right h0 i
#axiomsClean pair38_same_run

theorem pair39_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_19" i.val=right.mem "candidate_vto_copy_19" i.val)
    (i : Fin 1) :
    (original39Execution M left).val.mem "vlinalg_vector_norm_19" i.val=
      (candidate51Execution M right).val.mem "candidate_vlinalg_vector_norm_19" i.val := by
  simp only [original39Execution,candidate51Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_19",singleton_scatter_zero "candidate_vlinalg_vector_norm_19"]
  rw [dense_at 1 "vlinalg_vector_norm_19" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_19" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair39_same

theorem pair39_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original39.surfaceBody left=some lout)
    (re : run (model M) candidate51.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_19" i.val=right.mem "candidate_vto_copy_19" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_19" i.val=rout.mem "candidate_vlinalg_vector_norm_19" i.val := by
  have el : lout=(original39Execution M left).val := Option.some.inj (le.symm.trans (original39Execution M left).property)
  have er : rout=(candidate51Execution M right).val := Option.some.inj (re.symm.trans (candidate51Execution M right).property)
  rw [el,er]
  exact pair39_same M left right h0 i
#axiomsClean pair39_same_run

theorem pair40_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original40Execution M left).val.mem "vto_copy_20" i.val=
      (candidate20Execution M right).val.mem "candidate_vto_copy_20" i.val := by
  have bound : i.val+10240<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+10240,bound⟩
  simp only [original40Execution,candidate20Execution]
  rw [dense_at 512 "vto_copy_20" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_20" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair40_same

theorem pair40_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original40.surfaceBody left=some lout)
    (re : run (model M) candidate20.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_20" i.val=rout.mem "candidate_vto_copy_20" i.val := by
  have el : lout=(original40Execution M left).val := Option.some.inj (le.symm.trans (original40Execution M left).property)
  have er : rout=(candidate20Execution M right).val := Option.some.inj (re.symm.trans (candidate20Execution M right).property)
  rw [el,er]
  exact pair40_same M left right h0 i
#axiomsClean pair40_same_run

theorem pair41_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_20" i.val=right.mem "candidate_vto_copy_20" i.val)
    (i : Fin 1) :
    (original41Execution M left).val.mem "vlinalg_vector_norm_20" i.val=
      (candidate52Execution M right).val.mem "candidate_vlinalg_vector_norm_20" i.val := by
  simp only [original41Execution,candidate52Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_20",singleton_scatter_zero "candidate_vlinalg_vector_norm_20"]
  rw [dense_at 1 "vlinalg_vector_norm_20" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_20" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair41_same

theorem pair41_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original41.surfaceBody left=some lout)
    (re : run (model M) candidate52.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_20" i.val=right.mem "candidate_vto_copy_20" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_20" i.val=rout.mem "candidate_vlinalg_vector_norm_20" i.val := by
  have el : lout=(original41Execution M left).val := Option.some.inj (le.symm.trans (original41Execution M left).property)
  have er : rout=(candidate52Execution M right).val := Option.some.inj (re.symm.trans (candidate52Execution M right).property)
  rw [el,er]
  exact pair41_same M left right h0 i
#axiomsClean pair41_same_run

theorem pair42_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original42Execution M left).val.mem "vto_copy_21" i.val=
      (candidate21Execution M right).val.mem "candidate_vto_copy_21" i.val := by
  have bound : i.val+10752<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+10752,bound⟩
  simp only [original42Execution,candidate21Execution]
  rw [dense_at 512 "vto_copy_21" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_21" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair42_same

theorem pair42_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original42.surfaceBody left=some lout)
    (re : run (model M) candidate21.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_21" i.val=rout.mem "candidate_vto_copy_21" i.val := by
  have el : lout=(original42Execution M left).val := Option.some.inj (le.symm.trans (original42Execution M left).property)
  have er : rout=(candidate21Execution M right).val := Option.some.inj (re.symm.trans (candidate21Execution M right).property)
  rw [el,er]
  exact pair42_same M left right h0 i
#axiomsClean pair42_same_run

theorem pair43_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_21" i.val=right.mem "candidate_vto_copy_21" i.val)
    (i : Fin 1) :
    (original43Execution M left).val.mem "vlinalg_vector_norm_21" i.val=
      (candidate53Execution M right).val.mem "candidate_vlinalg_vector_norm_21" i.val := by
  simp only [original43Execution,candidate53Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_21",singleton_scatter_zero "candidate_vlinalg_vector_norm_21"]
  rw [dense_at 1 "vlinalg_vector_norm_21" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_21" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair43_same

theorem pair43_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original43.surfaceBody left=some lout)
    (re : run (model M) candidate53.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_21" i.val=right.mem "candidate_vto_copy_21" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_21" i.val=rout.mem "candidate_vlinalg_vector_norm_21" i.val := by
  have el : lout=(original43Execution M left).val := Option.some.inj (le.symm.trans (original43Execution M left).property)
  have er : rout=(candidate53Execution M right).val := Option.some.inj (re.symm.trans (candidate53Execution M right).property)
  rw [el,er]
  exact pair43_same M left right h0 i
#axiomsClean pair43_same_run

theorem pair44_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original44Execution M left).val.mem "vto_copy_22" i.val=
      (candidate22Execution M right).val.mem "candidate_vto_copy_22" i.val := by
  have bound : i.val+11264<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+11264,bound⟩
  simp only [original44Execution,candidate22Execution]
  rw [dense_at 512 "vto_copy_22" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_22" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair44_same

theorem pair44_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original44.surfaceBody left=some lout)
    (re : run (model M) candidate22.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_22" i.val=rout.mem "candidate_vto_copy_22" i.val := by
  have el : lout=(original44Execution M left).val := Option.some.inj (le.symm.trans (original44Execution M left).property)
  have er : rout=(candidate22Execution M right).val := Option.some.inj (re.symm.trans (candidate22Execution M right).property)
  rw [el,er]
  exact pair44_same M left right h0 i
#axiomsClean pair44_same_run

theorem pair45_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_22" i.val=right.mem "candidate_vto_copy_22" i.val)
    (i : Fin 1) :
    (original45Execution M left).val.mem "vlinalg_vector_norm_22" i.val=
      (candidate54Execution M right).val.mem "candidate_vlinalg_vector_norm_22" i.val := by
  simp only [original45Execution,candidate54Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_22",singleton_scatter_zero "candidate_vlinalg_vector_norm_22"]
  rw [dense_at 1 "vlinalg_vector_norm_22" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_22" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair45_same

theorem pair45_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original45.surfaceBody left=some lout)
    (re : run (model M) candidate54.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_22" i.val=right.mem "candidate_vto_copy_22" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_22" i.val=rout.mem "candidate_vlinalg_vector_norm_22" i.val := by
  have el : lout=(original45Execution M left).val := Option.some.inj (le.symm.trans (original45Execution M left).property)
  have er : rout=(candidate54Execution M right).val := Option.some.inj (re.symm.trans (candidate54Execution M right).property)
  rw [el,er]
  exact pair45_same M left right h0 i
#axiomsClean pair45_same_run

theorem pair46_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original46Execution M left).val.mem "vto_copy_23" i.val=
      (candidate23Execution M right).val.mem "candidate_vto_copy_23" i.val := by
  have bound : i.val+11776<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+11776,bound⟩
  simp only [original46Execution,candidate23Execution]
  rw [dense_at 512 "vto_copy_23" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_23" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair46_same

theorem pair46_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original46.surfaceBody left=some lout)
    (re : run (model M) candidate23.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_23" i.val=rout.mem "candidate_vto_copy_23" i.val := by
  have el : lout=(original46Execution M left).val := Option.some.inj (le.symm.trans (original46Execution M left).property)
  have er : rout=(candidate23Execution M right).val := Option.some.inj (re.symm.trans (candidate23Execution M right).property)
  rw [el,er]
  exact pair46_same M left right h0 i
#axiomsClean pair46_same_run

theorem pair47_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_23" i.val=right.mem "candidate_vto_copy_23" i.val)
    (i : Fin 1) :
    (original47Execution M left).val.mem "vlinalg_vector_norm_23" i.val=
      (candidate55Execution M right).val.mem "candidate_vlinalg_vector_norm_23" i.val := by
  simp only [original47Execution,candidate55Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_23",singleton_scatter_zero "candidate_vlinalg_vector_norm_23"]
  rw [dense_at 1 "vlinalg_vector_norm_23" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_23" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair47_same

theorem pair47_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original47.surfaceBody left=some lout)
    (re : run (model M) candidate55.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_23" i.val=right.mem "candidate_vto_copy_23" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_23" i.val=rout.mem "candidate_vlinalg_vector_norm_23" i.val := by
  have el : lout=(original47Execution M left).val := Option.some.inj (le.symm.trans (original47Execution M left).property)
  have er : rout=(candidate55Execution M right).val := Option.some.inj (re.symm.trans (candidate55Execution M right).property)
  rw [el,er]
  exact pair47_same M left right h0 i
#axiomsClean pair47_same_run

theorem pair48_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original48Execution M left).val.mem "vto_copy_24" i.val=
      (candidate24Execution M right).val.mem "candidate_vto_copy_24" i.val := by
  have bound : i.val+12288<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+12288,bound⟩
  simp only [original48Execution,candidate24Execution]
  rw [dense_at 512 "vto_copy_24" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_24" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair48_same

theorem pair48_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original48.surfaceBody left=some lout)
    (re : run (model M) candidate24.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_24" i.val=rout.mem "candidate_vto_copy_24" i.val := by
  have el : lout=(original48Execution M left).val := Option.some.inj (le.symm.trans (original48Execution M left).property)
  have er : rout=(candidate24Execution M right).val := Option.some.inj (re.symm.trans (candidate24Execution M right).property)
  rw [el,er]
  exact pair48_same M left right h0 i
#axiomsClean pair48_same_run

theorem pair49_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_24" i.val=right.mem "candidate_vto_copy_24" i.val)
    (i : Fin 1) :
    (original49Execution M left).val.mem "vlinalg_vector_norm_24" i.val=
      (candidate56Execution M right).val.mem "candidate_vlinalg_vector_norm_24" i.val := by
  simp only [original49Execution,candidate56Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_24",singleton_scatter_zero "candidate_vlinalg_vector_norm_24"]
  rw [dense_at 1 "vlinalg_vector_norm_24" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_24" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair49_same

theorem pair49_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original49.surfaceBody left=some lout)
    (re : run (model M) candidate56.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_24" i.val=right.mem "candidate_vto_copy_24" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_24" i.val=rout.mem "candidate_vlinalg_vector_norm_24" i.val := by
  have el : lout=(original49Execution M left).val := Option.some.inj (le.symm.trans (original49Execution M left).property)
  have er : rout=(candidate56Execution M right).val := Option.some.inj (re.symm.trans (candidate56Execution M right).property)
  rw [el,er]
  exact pair49_same M left right h0 i
#axiomsClean pair49_same_run

theorem pair50_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original50Execution M left).val.mem "vto_copy_25" i.val=
      (candidate25Execution M right).val.mem "candidate_vto_copy_25" i.val := by
  have bound : i.val+12800<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+12800,bound⟩
  simp only [original50Execution,candidate25Execution]
  rw [dense_at 512 "vto_copy_25" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_25" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair50_same

theorem pair50_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original50.surfaceBody left=some lout)
    (re : run (model M) candidate25.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_25" i.val=rout.mem "candidate_vto_copy_25" i.val := by
  have el : lout=(original50Execution M left).val := Option.some.inj (le.symm.trans (original50Execution M left).property)
  have er : rout=(candidate25Execution M right).val := Option.some.inj (re.symm.trans (candidate25Execution M right).property)
  rw [el,er]
  exact pair50_same M left right h0 i
#axiomsClean pair50_same_run

theorem pair51_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_25" i.val=right.mem "candidate_vto_copy_25" i.val)
    (i : Fin 1) :
    (original51Execution M left).val.mem "vlinalg_vector_norm_25" i.val=
      (candidate57Execution M right).val.mem "candidate_vlinalg_vector_norm_25" i.val := by
  simp only [original51Execution,candidate57Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_25",singleton_scatter_zero "candidate_vlinalg_vector_norm_25"]
  rw [dense_at 1 "vlinalg_vector_norm_25" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_25" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair51_same

theorem pair51_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original51.surfaceBody left=some lout)
    (re : run (model M) candidate57.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_25" i.val=right.mem "candidate_vto_copy_25" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_25" i.val=rout.mem "candidate_vlinalg_vector_norm_25" i.val := by
  have el : lout=(original51Execution M left).val := Option.some.inj (le.symm.trans (original51Execution M left).property)
  have er : rout=(candidate57Execution M right).val := Option.some.inj (re.symm.trans (candidate57Execution M right).property)
  rw [el,er]
  exact pair51_same M left right h0 i
#axiomsClean pair51_same_run

theorem pair52_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original52Execution M left).val.mem "vto_copy_26" i.val=
      (candidate26Execution M right).val.mem "candidate_vto_copy_26" i.val := by
  have bound : i.val+13312<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+13312,bound⟩
  simp only [original52Execution,candidate26Execution]
  rw [dense_at 512 "vto_copy_26" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_26" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair52_same

theorem pair52_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original52.surfaceBody left=some lout)
    (re : run (model M) candidate26.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_26" i.val=rout.mem "candidate_vto_copy_26" i.val := by
  have el : lout=(original52Execution M left).val := Option.some.inj (le.symm.trans (original52Execution M left).property)
  have er : rout=(candidate26Execution M right).val := Option.some.inj (re.symm.trans (candidate26Execution M right).property)
  rw [el,er]
  exact pair52_same M left right h0 i
#axiomsClean pair52_same_run

theorem pair53_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_26" i.val=right.mem "candidate_vto_copy_26" i.val)
    (i : Fin 1) :
    (original53Execution M left).val.mem "vlinalg_vector_norm_26" i.val=
      (candidate58Execution M right).val.mem "candidate_vlinalg_vector_norm_26" i.val := by
  simp only [original53Execution,candidate58Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_26",singleton_scatter_zero "candidate_vlinalg_vector_norm_26"]
  rw [dense_at 1 "vlinalg_vector_norm_26" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_26" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair53_same

theorem pair53_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original53.surfaceBody left=some lout)
    (re : run (model M) candidate58.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_26" i.val=right.mem "candidate_vto_copy_26" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_26" i.val=rout.mem "candidate_vlinalg_vector_norm_26" i.val := by
  have el : lout=(original53Execution M left).val := Option.some.inj (le.symm.trans (original53Execution M left).property)
  have er : rout=(candidate58Execution M right).val := Option.some.inj (re.symm.trans (candidate58Execution M right).property)
  rw [el,er]
  exact pair53_same M left right h0 i
#axiomsClean pair53_same_run

theorem pair54_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original54Execution M left).val.mem "vto_copy_27" i.val=
      (candidate27Execution M right).val.mem "candidate_vto_copy_27" i.val := by
  have bound : i.val+13824<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+13824,bound⟩
  simp only [original54Execution,candidate27Execution]
  rw [dense_at 512 "vto_copy_27" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_27" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair54_same

theorem pair54_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original54.surfaceBody left=some lout)
    (re : run (model M) candidate27.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_27" i.val=rout.mem "candidate_vto_copy_27" i.val := by
  have el : lout=(original54Execution M left).val := Option.some.inj (le.symm.trans (original54Execution M left).property)
  have er : rout=(candidate27Execution M right).val := Option.some.inj (re.symm.trans (candidate27Execution M right).property)
  rw [el,er]
  exact pair54_same M left right h0 i
#axiomsClean pair54_same_run

theorem pair55_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_27" i.val=right.mem "candidate_vto_copy_27" i.val)
    (i : Fin 1) :
    (original55Execution M left).val.mem "vlinalg_vector_norm_27" i.val=
      (candidate59Execution M right).val.mem "candidate_vlinalg_vector_norm_27" i.val := by
  simp only [original55Execution,candidate59Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_27",singleton_scatter_zero "candidate_vlinalg_vector_norm_27"]
  rw [dense_at 1 "vlinalg_vector_norm_27" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_27" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair55_same

theorem pair55_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original55.surfaceBody left=some lout)
    (re : run (model M) candidate59.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_27" i.val=right.mem "candidate_vto_copy_27" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_27" i.val=rout.mem "candidate_vlinalg_vector_norm_27" i.val := by
  have el : lout=(original55Execution M left).val := Option.some.inj (le.symm.trans (original55Execution M left).property)
  have er : rout=(candidate59Execution M right).val := Option.some.inj (re.symm.trans (candidate59Execution M right).property)
  rw [el,er]
  exact pair55_same M left right h0 i
#axiomsClean pair55_same_run

theorem pair56_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original56Execution M left).val.mem "vto_copy_28" i.val=
      (candidate28Execution M right).val.mem "candidate_vto_copy_28" i.val := by
  have bound : i.val+14336<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+14336,bound⟩
  simp only [original56Execution,candidate28Execution]
  rw [dense_at 512 "vto_copy_28" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_28" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair56_same

theorem pair56_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original56.surfaceBody left=some lout)
    (re : run (model M) candidate28.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_28" i.val=rout.mem "candidate_vto_copy_28" i.val := by
  have el : lout=(original56Execution M left).val := Option.some.inj (le.symm.trans (original56Execution M left).property)
  have er : rout=(candidate28Execution M right).val := Option.some.inj (re.symm.trans (candidate28Execution M right).property)
  rw [el,er]
  exact pair56_same M left right h0 i
#axiomsClean pair56_same_run

theorem pair57_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_28" i.val=right.mem "candidate_vto_copy_28" i.val)
    (i : Fin 1) :
    (original57Execution M left).val.mem "vlinalg_vector_norm_28" i.val=
      (candidate60Execution M right).val.mem "candidate_vlinalg_vector_norm_28" i.val := by
  simp only [original57Execution,candidate60Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_28",singleton_scatter_zero "candidate_vlinalg_vector_norm_28"]
  rw [dense_at 1 "vlinalg_vector_norm_28" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_28" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair57_same

theorem pair57_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original57.surfaceBody left=some lout)
    (re : run (model M) candidate60.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_28" i.val=right.mem "candidate_vto_copy_28" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_28" i.val=rout.mem "candidate_vlinalg_vector_norm_28" i.val := by
  have el : lout=(original57Execution M left).val := Option.some.inj (le.symm.trans (original57Execution M left).property)
  have er : rout=(candidate60Execution M right).val := Option.some.inj (re.symm.trans (candidate60Execution M right).property)
  rw [el,er]
  exact pair57_same M left right h0 i
#axiomsClean pair57_same_run

theorem pair58_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original58Execution M left).val.mem "vto_copy_29" i.val=
      (candidate29Execution M right).val.mem "candidate_vto_copy_29" i.val := by
  have bound : i.val+14848<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+14848,bound⟩
  simp only [original58Execution,candidate29Execution]
  rw [dense_at 512 "vto_copy_29" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_29" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair58_same

theorem pair58_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original58.surfaceBody left=some lout)
    (re : run (model M) candidate29.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_29" i.val=rout.mem "candidate_vto_copy_29" i.val := by
  have el : lout=(original58Execution M left).val := Option.some.inj (le.symm.trans (original58Execution M left).property)
  have er : rout=(candidate29Execution M right).val := Option.some.inj (re.symm.trans (candidate29Execution M right).property)
  rw [el,er]
  exact pair58_same M left right h0 i
#axiomsClean pair58_same_run

theorem pair59_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_29" i.val=right.mem "candidate_vto_copy_29" i.val)
    (i : Fin 1) :
    (original59Execution M left).val.mem "vlinalg_vector_norm_29" i.val=
      (candidate61Execution M right).val.mem "candidate_vlinalg_vector_norm_29" i.val := by
  simp only [original59Execution,candidate61Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_29",singleton_scatter_zero "candidate_vlinalg_vector_norm_29"]
  rw [dense_at 1 "vlinalg_vector_norm_29" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_29" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair59_same

theorem pair59_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original59.surfaceBody left=some lout)
    (re : run (model M) candidate61.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_29" i.val=right.mem "candidate_vto_copy_29" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_29" i.val=rout.mem "candidate_vlinalg_vector_norm_29" i.val := by
  have el : lout=(original59Execution M left).val := Option.some.inj (le.symm.trans (original59Execution M left).property)
  have er : rout=(candidate61Execution M right).val := Option.some.inj (re.symm.trans (candidate61Execution M right).property)
  rw [el,er]
  exact pair59_same M left right h0 i
#axiomsClean pair59_same_run

theorem pair60_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original60Execution M left).val.mem "vto_copy_30" i.val=
      (candidate30Execution M right).val.mem "candidate_vto_copy_30" i.val := by
  have bound : i.val+15360<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+15360,bound⟩
  simp only [original60Execution,candidate30Execution]
  rw [dense_at 512 "vto_copy_30" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_30" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair60_same

theorem pair60_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original60.surfaceBody left=some lout)
    (re : run (model M) candidate30.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_30" i.val=rout.mem "candidate_vto_copy_30" i.val := by
  have el : lout=(original60Execution M left).val := Option.some.inj (le.symm.trans (original60Execution M left).property)
  have er : rout=(candidate30Execution M right).val := Option.some.inj (re.symm.trans (candidate30Execution M right).property)
  rw [el,er]
  exact pair60_same M left right h0 i
#axiomsClean pair60_same_run

theorem pair61_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_30" i.val=right.mem "candidate_vto_copy_30" i.val)
    (i : Fin 1) :
    (original61Execution M left).val.mem "vlinalg_vector_norm_30" i.val=
      (candidate62Execution M right).val.mem "candidate_vlinalg_vector_norm_30" i.val := by
  simp only [original61Execution,candidate62Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_30",singleton_scatter_zero "candidate_vlinalg_vector_norm_30"]
  rw [dense_at 1 "vlinalg_vector_norm_30" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_30" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair61_same

theorem pair61_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original61.surfaceBody left=some lout)
    (re : run (model M) candidate62.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_30" i.val=right.mem "candidate_vto_copy_30" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_30" i.val=rout.mem "candidate_vlinalg_vector_norm_30" i.val := by
  have el : lout=(original61Execution M left).val := Option.some.inj (le.symm.trans (original61Execution M left).property)
  have er : rout=(candidate62Execution M right).val := Option.some.inj (re.symm.trans (candidate62Execution M right).property)
  rw [el,er]
  exact pair61_same M left right h0 i
#axiomsClean pair61_same_run

theorem pair62_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) :
    (original62Execution M left).val.mem "vto_copy_31" i.val=
      (candidate31Execution M right).val.mem "candidate_vto_copy_31" i.val := by
  have bound : i.val+15872<16384 := by have hi:=i.isLt;omega
  have r0 := h0 ⟨i.val+15872,bound⟩
  simp only [original62Execution,candidate31Execution]
  rw [dense_at 512 "vto_copy_31" _ _ i.val i.isLt,
    dense_at 512 "candidate_vto_copy_31" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.add_zero] at r0
  try rw [r0]
  try rfl
#axiomsClean pair62_same

theorem pair62_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original62.surfaceBody left=some lout)
    (re : run (model M) candidate31.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 16384, left.mem "input0" i.val=right.mem "input0" i.val)
    (i : Fin 512) : lout.mem "vto_copy_31" i.val=rout.mem "candidate_vto_copy_31" i.val := by
  have el : lout=(original62Execution M left).val := Option.some.inj (le.symm.trans (original62Execution M left).property)
  have er : rout=(candidate31Execution M right).val := Option.some.inj (re.symm.trans (candidate31Execution M right).property)
  rw [el,er]
  exact pair62_same M left right h0 i
#axiomsClean pair62_same_run

theorem pair63_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_31" i.val=right.mem "candidate_vto_copy_31" i.val)
    (i : Fin 1) :
    (original63Execution M left).val.mem "vlinalg_vector_norm_31" i.val=
      (candidate63Execution M right).val.mem "candidate_vlinalg_vector_norm_31" i.val := by
  simp only [original63Execution,candidate63Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_31",singleton_scatter_zero "candidate_vlinalg_vector_norm_31"]
  rw [dense_at 1 "vlinalg_vector_norm_31" _ _ i.val i.isLt,
    dense_at 1 "candidate_vlinalg_vector_norm_31" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp_rw [h0]
  try rfl
#axiomsClean pair63_same

theorem pair63_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original63.surfaceBody left=some lout)
    (re : run (model M) candidate63.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 512, left.mem "vto_copy_31" i.val=right.mem "candidate_vto_copy_31" i.val)
    (i : Fin 1) : lout.mem "vlinalg_vector_norm_31" i.val=rout.mem "candidate_vlinalg_vector_norm_31" i.val := by
  have el : lout=(original63Execution M left).val := Option.some.inj (le.symm.trans (original63Execution M left).property)
  have er : rout=(candidate63Execution M right).val := Option.some.inj (re.symm.trans (candidate63Execution M right).property)
  rw [el,er]
  exact pair63_same M left right h0 i
#axiomsClean pair63_same_run

theorem pair64_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm" i.val=right.mem "candidate_vlinalg_vector_norm" i.val)
    (h1 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_1" i.val=right.mem "candidate_vlinalg_vector_norm_1" i.val)
    (h2 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_2" i.val=right.mem "candidate_vlinalg_vector_norm_2" i.val)
    (h3 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_3" i.val=right.mem "candidate_vlinalg_vector_norm_3" i.val)
    (h4 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_4" i.val=right.mem "candidate_vlinalg_vector_norm_4" i.val)
    (h5 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_5" i.val=right.mem "candidate_vlinalg_vector_norm_5" i.val)
    (h6 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_6" i.val=right.mem "candidate_vlinalg_vector_norm_6" i.val)
    (h7 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_7" i.val=right.mem "candidate_vlinalg_vector_norm_7" i.val)
    (h8 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_8" i.val=right.mem "candidate_vlinalg_vector_norm_8" i.val)
    (h9 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_9" i.val=right.mem "candidate_vlinalg_vector_norm_9" i.val)
    (h10 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_10" i.val=right.mem "candidate_vlinalg_vector_norm_10" i.val)
    (h11 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_11" i.val=right.mem "candidate_vlinalg_vector_norm_11" i.val)
    (h12 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_12" i.val=right.mem "candidate_vlinalg_vector_norm_12" i.val)
    (h13 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_13" i.val=right.mem "candidate_vlinalg_vector_norm_13" i.val)
    (h14 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_14" i.val=right.mem "candidate_vlinalg_vector_norm_14" i.val)
    (h15 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_15" i.val=right.mem "candidate_vlinalg_vector_norm_15" i.val)
    (h16 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_16" i.val=right.mem "candidate_vlinalg_vector_norm_16" i.val)
    (h17 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_17" i.val=right.mem "candidate_vlinalg_vector_norm_17" i.val)
    (h18 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_18" i.val=right.mem "candidate_vlinalg_vector_norm_18" i.val)
    (h19 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_19" i.val=right.mem "candidate_vlinalg_vector_norm_19" i.val)
    (h20 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_20" i.val=right.mem "candidate_vlinalg_vector_norm_20" i.val)
    (h21 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_21" i.val=right.mem "candidate_vlinalg_vector_norm_21" i.val)
    (h22 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_22" i.val=right.mem "candidate_vlinalg_vector_norm_22" i.val)
    (h23 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_23" i.val=right.mem "candidate_vlinalg_vector_norm_23" i.val)
    (h24 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_24" i.val=right.mem "candidate_vlinalg_vector_norm_24" i.val)
    (h25 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_25" i.val=right.mem "candidate_vlinalg_vector_norm_25" i.val)
    (h26 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_26" i.val=right.mem "candidate_vlinalg_vector_norm_26" i.val)
    (h27 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_27" i.val=right.mem "candidate_vlinalg_vector_norm_27" i.val)
    (h28 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_28" i.val=right.mem "candidate_vlinalg_vector_norm_28" i.val)
    (h29 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_29" i.val=right.mem "candidate_vlinalg_vector_norm_29" i.val)
    (h30 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_30" i.val=right.mem "candidate_vlinalg_vector_norm_30" i.val)
    (h31 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_31" i.val=right.mem "candidate_vlinalg_vector_norm_31" i.val)
    (i : Fin 32) :
    (original64Execution M left).val.mem "vstack" i.val=
      (candidate64Execution M right).val.mem "candidate_vstack" i.val := by
  have r0 := h0 (0 : Fin 1)
  have r1 := h1 (0 : Fin 1)
  have r2 := h2 (0 : Fin 1)
  have r3 := h3 (0 : Fin 1)
  have r4 := h4 (0 : Fin 1)
  have r5 := h5 (0 : Fin 1)
  have r6 := h6 (0 : Fin 1)
  have r7 := h7 (0 : Fin 1)
  have r8 := h8 (0 : Fin 1)
  have r9 := h9 (0 : Fin 1)
  have r10 := h10 (0 : Fin 1)
  have r11 := h11 (0 : Fin 1)
  have r12 := h12 (0 : Fin 1)
  have r13 := h13 (0 : Fin 1)
  have r14 := h14 (0 : Fin 1)
  have r15 := h15 (0 : Fin 1)
  have r16 := h16 (0 : Fin 1)
  have r17 := h17 (0 : Fin 1)
  have r18 := h18 (0 : Fin 1)
  have r19 := h19 (0 : Fin 1)
  have r20 := h20 (0 : Fin 1)
  have r21 := h21 (0 : Fin 1)
  have r22 := h22 (0 : Fin 1)
  have r23 := h23 (0 : Fin 1)
  have r24 := h24 (0 : Fin 1)
  have r25 := h25 (0 : Fin 1)
  have r26 := h26 (0 : Fin 1)
  have r27 := h27 (0 : Fin 1)
  have r28 := h28 (0 : Fin 1)
  have r29 := h29 (0 : Fin 1)
  have r30 := h30 (0 : Fin 1)
  have r31 := h31 (0 : Fin 1)
  simp only [original64Execution,candidate64Execution]
  rw [dense_at 32 "vstack" _ _ i.val i.isLt,
    dense_at 32 "candidate_vstack" _ _ i.val i.isLt]
  simp only [Fin.val_zero] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]
#axiomsClean pair64_same

theorem pair64_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original64.surfaceBody left=some lout)
    (re : run (model M) candidate64.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm" i.val=right.mem "candidate_vlinalg_vector_norm" i.val)
    (h1 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_1" i.val=right.mem "candidate_vlinalg_vector_norm_1" i.val)
    (h2 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_2" i.val=right.mem "candidate_vlinalg_vector_norm_2" i.val)
    (h3 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_3" i.val=right.mem "candidate_vlinalg_vector_norm_3" i.val)
    (h4 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_4" i.val=right.mem "candidate_vlinalg_vector_norm_4" i.val)
    (h5 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_5" i.val=right.mem "candidate_vlinalg_vector_norm_5" i.val)
    (h6 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_6" i.val=right.mem "candidate_vlinalg_vector_norm_6" i.val)
    (h7 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_7" i.val=right.mem "candidate_vlinalg_vector_norm_7" i.val)
    (h8 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_8" i.val=right.mem "candidate_vlinalg_vector_norm_8" i.val)
    (h9 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_9" i.val=right.mem "candidate_vlinalg_vector_norm_9" i.val)
    (h10 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_10" i.val=right.mem "candidate_vlinalg_vector_norm_10" i.val)
    (h11 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_11" i.val=right.mem "candidate_vlinalg_vector_norm_11" i.val)
    (h12 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_12" i.val=right.mem "candidate_vlinalg_vector_norm_12" i.val)
    (h13 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_13" i.val=right.mem "candidate_vlinalg_vector_norm_13" i.val)
    (h14 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_14" i.val=right.mem "candidate_vlinalg_vector_norm_14" i.val)
    (h15 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_15" i.val=right.mem "candidate_vlinalg_vector_norm_15" i.val)
    (h16 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_16" i.val=right.mem "candidate_vlinalg_vector_norm_16" i.val)
    (h17 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_17" i.val=right.mem "candidate_vlinalg_vector_norm_17" i.val)
    (h18 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_18" i.val=right.mem "candidate_vlinalg_vector_norm_18" i.val)
    (h19 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_19" i.val=right.mem "candidate_vlinalg_vector_norm_19" i.val)
    (h20 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_20" i.val=right.mem "candidate_vlinalg_vector_norm_20" i.val)
    (h21 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_21" i.val=right.mem "candidate_vlinalg_vector_norm_21" i.val)
    (h22 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_22" i.val=right.mem "candidate_vlinalg_vector_norm_22" i.val)
    (h23 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_23" i.val=right.mem "candidate_vlinalg_vector_norm_23" i.val)
    (h24 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_24" i.val=right.mem "candidate_vlinalg_vector_norm_24" i.val)
    (h25 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_25" i.val=right.mem "candidate_vlinalg_vector_norm_25" i.val)
    (h26 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_26" i.val=right.mem "candidate_vlinalg_vector_norm_26" i.val)
    (h27 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_27" i.val=right.mem "candidate_vlinalg_vector_norm_27" i.val)
    (h28 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_28" i.val=right.mem "candidate_vlinalg_vector_norm_28" i.val)
    (h29 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_29" i.val=right.mem "candidate_vlinalg_vector_norm_29" i.val)
    (h30 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_30" i.val=right.mem "candidate_vlinalg_vector_norm_30" i.val)
    (h31 : ∀ i : Fin 1, left.mem "vlinalg_vector_norm_31" i.val=right.mem "candidate_vlinalg_vector_norm_31" i.val)
    (i : Fin 32) : lout.mem "vstack" i.val=rout.mem "candidate_vstack" i.val := by
  have el : lout=(original64Execution M left).val := Option.some.inj (le.symm.trans (original64Execution M left).property)
  have er : rout=(candidate64Execution M right).val := Option.some.inj (re.symm.trans (candidate64Execution M right).property)
  rw [el,er]
  exact pair64_same M left right h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 i
#axiomsClean pair64_same_run

theorem pair65_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 32, left.mem "vstack" i.val=right.mem "candidate_vstack" i.val)
    (i : Fin 32) :
    (original65Execution M left).val.mem "vto_copy_32" i.val=
      (candidate65Execution M right).val.mem "candidate_vto_copy_32" i.val := by
  simp only [original65Execution,candidate65Execution]
  rw [dense_at 32 "vto_copy_32" _ _ i.val i.isLt,
    dense_at 32 "candidate_vto_copy_32" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.mod_eq_of_lt i.isLt]
  try rw [h0 i]
  try rfl
#axiomsClean pair65_same

theorem pair65_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original65.surfaceBody left=some lout)
    (re : run (model M) candidate65.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 32, left.mem "vstack" i.val=right.mem "candidate_vstack" i.val)
    (i : Fin 32) : lout.mem "vto_copy_32" i.val=rout.mem "candidate_vto_copy_32" i.val := by
  have el : lout=(original65Execution M left).val := Option.some.inj (le.symm.trans (original65Execution M left).property)
  have er : rout=(candidate65Execution M right).val := Option.some.inj (re.symm.trans (candidate65Execution M right).property)
  rw [el,er]
  exact pair65_same M left right h0 i
#axiomsClean pair65_same_run

theorem pair66_same {α : Type} [Inhabited α] (M : Algebra α) (left right : State α)
    (h0 : ∀ i : Fin 32, left.mem "vto_copy_32" i.val=right.mem "candidate_vto_copy_32" i.val)
    (i : Fin 32) :
    (original66Execution M left).val.mem "out" i.val=
      (candidate66Execution M right).val.mem "candidate_vcat" i.val := by
  simp only [original66Execution,candidate66Execution]
  rw [dense_at 32 "out" _ _ i.val i.isLt,
    dense_at 32 "candidate_vcat" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,integralMod,cast64,Broadcast.leftIndex,Broadcast.rightIndex,id_eq,Nat.sub_zero]
  try simp only [Nat.mod_eq_of_lt i.isLt]
  try rw [h0 i]
  try rfl
#axiomsClean pair66_same

theorem pair66_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) original66.surfaceBody left=some lout)
    (re : run (model M) candidate66.surfaceBody right=some rout)
    (h0 : ∀ i : Fin 32, left.mem "vto_copy_32" i.val=right.mem "candidate_vto_copy_32" i.val)
    (i : Fin 32) : lout.mem "out" i.val=rout.mem "candidate_vcat" i.val := by
  have el : lout=(original66Execution M left).val := Option.some.inj (le.symm.trans (original66Execution M left).property)
  have er : rout=(candidate66Execution M right).val := Option.some.inj (re.symm.trans (candidate66Execution M right).property)
  rw [el,er]
  exact pair66_same M left right h0 i
#axiomsClean pair66_same_run

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

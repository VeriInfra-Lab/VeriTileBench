import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Stages
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original0.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original0Execution M initial).val := Option.some.inj (executed.symm.trans (original0Execution M initial).property)
  rw [same]
  simp only [original0Execution]
  rw [dense_frame 512 "vto_copy" _ _ q offset outside]
#axiomsClean original0_frame_run

theorem original1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original1.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original1Execution M initial).val := Option.some.inj (executed.symm.trans (original1Execution M initial).property)
  rw [same]
  simp only [original1Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm"]
  rw [dense_frame 1 "vlinalg_vector_norm" _ _ q offset outside]
#axiomsClean original1_frame_run

theorem original2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original2.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_1" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original2Execution M initial).val := Option.some.inj (executed.symm.trans (original2Execution M initial).property)
  rw [same]
  simp only [original2Execution]
  rw [dense_frame 512 "vto_copy_1" _ _ q offset outside]
#axiomsClean original2_frame_run

theorem original3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original3.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_1" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original3Execution M initial).val := Option.some.inj (executed.symm.trans (original3Execution M initial).property)
  rw [same]
  simp only [original3Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_1"]
  rw [dense_frame 1 "vlinalg_vector_norm_1" _ _ q offset outside]
#axiomsClean original3_frame_run

theorem original4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original4.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_2" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original4Execution M initial).val := Option.some.inj (executed.symm.trans (original4Execution M initial).property)
  rw [same]
  simp only [original4Execution]
  rw [dense_frame 512 "vto_copy_2" _ _ q offset outside]
#axiomsClean original4_frame_run

theorem original5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original5.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_2" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original5Execution M initial).val := Option.some.inj (executed.symm.trans (original5Execution M initial).property)
  rw [same]
  simp only [original5Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_2"]
  rw [dense_frame 1 "vlinalg_vector_norm_2" _ _ q offset outside]
#axiomsClean original5_frame_run

theorem original6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original6.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_3" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original6Execution M initial).val := Option.some.inj (executed.symm.trans (original6Execution M initial).property)
  rw [same]
  simp only [original6Execution]
  rw [dense_frame 512 "vto_copy_3" _ _ q offset outside]
#axiomsClean original6_frame_run

theorem original7_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original7.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_3" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original7Execution M initial).val := Option.some.inj (executed.symm.trans (original7Execution M initial).property)
  rw [same]
  simp only [original7Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_3"]
  rw [dense_frame 1 "vlinalg_vector_norm_3" _ _ q offset outside]
#axiomsClean original7_frame_run

theorem original8_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original8.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_4" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original8Execution M initial).val := Option.some.inj (executed.symm.trans (original8Execution M initial).property)
  rw [same]
  simp only [original8Execution]
  rw [dense_frame 512 "vto_copy_4" _ _ q offset outside]
#axiomsClean original8_frame_run

theorem original9_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original9.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_4" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original9Execution M initial).val := Option.some.inj (executed.symm.trans (original9Execution M initial).property)
  rw [same]
  simp only [original9Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_4"]
  rw [dense_frame 1 "vlinalg_vector_norm_4" _ _ q offset outside]
#axiomsClean original9_frame_run

theorem original10_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original10.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_5" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original10Execution M initial).val := Option.some.inj (executed.symm.trans (original10Execution M initial).property)
  rw [same]
  simp only [original10Execution]
  rw [dense_frame 512 "vto_copy_5" _ _ q offset outside]
#axiomsClean original10_frame_run

theorem original11_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original11.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_5" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original11Execution M initial).val := Option.some.inj (executed.symm.trans (original11Execution M initial).property)
  rw [same]
  simp only [original11Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_5"]
  rw [dense_frame 1 "vlinalg_vector_norm_5" _ _ q offset outside]
#axiomsClean original11_frame_run

theorem original12_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original12.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_6" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original12Execution M initial).val := Option.some.inj (executed.symm.trans (original12Execution M initial).property)
  rw [same]
  simp only [original12Execution]
  rw [dense_frame 512 "vto_copy_6" _ _ q offset outside]
#axiomsClean original12_frame_run

theorem original13_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original13.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_6" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original13Execution M initial).val := Option.some.inj (executed.symm.trans (original13Execution M initial).property)
  rw [same]
  simp only [original13Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_6"]
  rw [dense_frame 1 "vlinalg_vector_norm_6" _ _ q offset outside]
#axiomsClean original13_frame_run

theorem original14_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original14.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_7" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original14Execution M initial).val := Option.some.inj (executed.symm.trans (original14Execution M initial).property)
  rw [same]
  simp only [original14Execution]
  rw [dense_frame 512 "vto_copy_7" _ _ q offset outside]
#axiomsClean original14_frame_run

theorem original15_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original15.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_7" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original15Execution M initial).val := Option.some.inj (executed.symm.trans (original15Execution M initial).property)
  rw [same]
  simp only [original15Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_7"]
  rw [dense_frame 1 "vlinalg_vector_norm_7" _ _ q offset outside]
#axiomsClean original15_frame_run

theorem original16_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original16.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_8" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original16Execution M initial).val := Option.some.inj (executed.symm.trans (original16Execution M initial).property)
  rw [same]
  simp only [original16Execution]
  rw [dense_frame 512 "vto_copy_8" _ _ q offset outside]
#axiomsClean original16_frame_run

theorem original17_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original17.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_8" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original17Execution M initial).val := Option.some.inj (executed.symm.trans (original17Execution M initial).property)
  rw [same]
  simp only [original17Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_8"]
  rw [dense_frame 1 "vlinalg_vector_norm_8" _ _ q offset outside]
#axiomsClean original17_frame_run

theorem original18_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original18.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_9" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original18Execution M initial).val := Option.some.inj (executed.symm.trans (original18Execution M initial).property)
  rw [same]
  simp only [original18Execution]
  rw [dense_frame 512 "vto_copy_9" _ _ q offset outside]
#axiomsClean original18_frame_run

theorem original19_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original19.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_9" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original19Execution M initial).val := Option.some.inj (executed.symm.trans (original19Execution M initial).property)
  rw [same]
  simp only [original19Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_9"]
  rw [dense_frame 1 "vlinalg_vector_norm_9" _ _ q offset outside]
#axiomsClean original19_frame_run

theorem original20_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original20.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_10" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original20Execution M initial).val := Option.some.inj (executed.symm.trans (original20Execution M initial).property)
  rw [same]
  simp only [original20Execution]
  rw [dense_frame 512 "vto_copy_10" _ _ q offset outside]
#axiomsClean original20_frame_run

theorem original21_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original21.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_10" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original21Execution M initial).val := Option.some.inj (executed.symm.trans (original21Execution M initial).property)
  rw [same]
  simp only [original21Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_10"]
  rw [dense_frame 1 "vlinalg_vector_norm_10" _ _ q offset outside]
#axiomsClean original21_frame_run

theorem original22_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original22.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_11" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original22Execution M initial).val := Option.some.inj (executed.symm.trans (original22Execution M initial).property)
  rw [same]
  simp only [original22Execution]
  rw [dense_frame 512 "vto_copy_11" _ _ q offset outside]
#axiomsClean original22_frame_run

theorem original23_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original23.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_11" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original23Execution M initial).val := Option.some.inj (executed.symm.trans (original23Execution M initial).property)
  rw [same]
  simp only [original23Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_11"]
  rw [dense_frame 1 "vlinalg_vector_norm_11" _ _ q offset outside]
#axiomsClean original23_frame_run

theorem original24_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original24.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_12" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original24Execution M initial).val := Option.some.inj (executed.symm.trans (original24Execution M initial).property)
  rw [same]
  simp only [original24Execution]
  rw [dense_frame 512 "vto_copy_12" _ _ q offset outside]
#axiomsClean original24_frame_run

theorem original25_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original25.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_12" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original25Execution M initial).val := Option.some.inj (executed.symm.trans (original25Execution M initial).property)
  rw [same]
  simp only [original25Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_12"]
  rw [dense_frame 1 "vlinalg_vector_norm_12" _ _ q offset outside]
#axiomsClean original25_frame_run

theorem original26_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original26.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_13" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original26Execution M initial).val := Option.some.inj (executed.symm.trans (original26Execution M initial).property)
  rw [same]
  simp only [original26Execution]
  rw [dense_frame 512 "vto_copy_13" _ _ q offset outside]
#axiomsClean original26_frame_run

theorem original27_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original27.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_13" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original27Execution M initial).val := Option.some.inj (executed.symm.trans (original27Execution M initial).property)
  rw [same]
  simp only [original27Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_13"]
  rw [dense_frame 1 "vlinalg_vector_norm_13" _ _ q offset outside]
#axiomsClean original27_frame_run

theorem original28_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original28.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_14" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original28Execution M initial).val := Option.some.inj (executed.symm.trans (original28Execution M initial).property)
  rw [same]
  simp only [original28Execution]
  rw [dense_frame 512 "vto_copy_14" _ _ q offset outside]
#axiomsClean original28_frame_run

theorem original29_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original29.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_14" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original29Execution M initial).val := Option.some.inj (executed.symm.trans (original29Execution M initial).property)
  rw [same]
  simp only [original29Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_14"]
  rw [dense_frame 1 "vlinalg_vector_norm_14" _ _ q offset outside]
#axiomsClean original29_frame_run

theorem original30_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original30.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_15" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original30Execution M initial).val := Option.some.inj (executed.symm.trans (original30Execution M initial).property)
  rw [same]
  simp only [original30Execution]
  rw [dense_frame 512 "vto_copy_15" _ _ q offset outside]
#axiomsClean original30_frame_run

theorem original31_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original31.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_15" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original31Execution M initial).val := Option.some.inj (executed.symm.trans (original31Execution M initial).property)
  rw [same]
  simp only [original31Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_15"]
  rw [dense_frame 1 "vlinalg_vector_norm_15" _ _ q offset outside]
#axiomsClean original31_frame_run

theorem original32_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original32.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_16" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original32Execution M initial).val := Option.some.inj (executed.symm.trans (original32Execution M initial).property)
  rw [same]
  simp only [original32Execution]
  rw [dense_frame 512 "vto_copy_16" _ _ q offset outside]
#axiomsClean original32_frame_run

theorem original33_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original33.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_16" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original33Execution M initial).val := Option.some.inj (executed.symm.trans (original33Execution M initial).property)
  rw [same]
  simp only [original33Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_16"]
  rw [dense_frame 1 "vlinalg_vector_norm_16" _ _ q offset outside]
#axiomsClean original33_frame_run

theorem original34_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original34.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_17" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original34Execution M initial).val := Option.some.inj (executed.symm.trans (original34Execution M initial).property)
  rw [same]
  simp only [original34Execution]
  rw [dense_frame 512 "vto_copy_17" _ _ q offset outside]
#axiomsClean original34_frame_run

theorem original35_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original35.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_17" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original35Execution M initial).val := Option.some.inj (executed.symm.trans (original35Execution M initial).property)
  rw [same]
  simp only [original35Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_17"]
  rw [dense_frame 1 "vlinalg_vector_norm_17" _ _ q offset outside]
#axiomsClean original35_frame_run

theorem original36_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original36.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_18" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original36Execution M initial).val := Option.some.inj (executed.symm.trans (original36Execution M initial).property)
  rw [same]
  simp only [original36Execution]
  rw [dense_frame 512 "vto_copy_18" _ _ q offset outside]
#axiomsClean original36_frame_run

theorem original37_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original37.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_18" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original37Execution M initial).val := Option.some.inj (executed.symm.trans (original37Execution M initial).property)
  rw [same]
  simp only [original37Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_18"]
  rw [dense_frame 1 "vlinalg_vector_norm_18" _ _ q offset outside]
#axiomsClean original37_frame_run

theorem original38_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original38.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_19" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original38Execution M initial).val := Option.some.inj (executed.symm.trans (original38Execution M initial).property)
  rw [same]
  simp only [original38Execution]
  rw [dense_frame 512 "vto_copy_19" _ _ q offset outside]
#axiomsClean original38_frame_run

theorem original39_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original39.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_19" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original39Execution M initial).val := Option.some.inj (executed.symm.trans (original39Execution M initial).property)
  rw [same]
  simp only [original39Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_19"]
  rw [dense_frame 1 "vlinalg_vector_norm_19" _ _ q offset outside]
#axiomsClean original39_frame_run

theorem original40_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original40.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_20" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original40Execution M initial).val := Option.some.inj (executed.symm.trans (original40Execution M initial).property)
  rw [same]
  simp only [original40Execution]
  rw [dense_frame 512 "vto_copy_20" _ _ q offset outside]
#axiomsClean original40_frame_run

theorem original41_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original41.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_20" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original41Execution M initial).val := Option.some.inj (executed.symm.trans (original41Execution M initial).property)
  rw [same]
  simp only [original41Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_20"]
  rw [dense_frame 1 "vlinalg_vector_norm_20" _ _ q offset outside]
#axiomsClean original41_frame_run

theorem original42_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original42.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_21" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original42Execution M initial).val := Option.some.inj (executed.symm.trans (original42Execution M initial).property)
  rw [same]
  simp only [original42Execution]
  rw [dense_frame 512 "vto_copy_21" _ _ q offset outside]
#axiomsClean original42_frame_run

theorem original43_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original43.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_21" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original43Execution M initial).val := Option.some.inj (executed.symm.trans (original43Execution M initial).property)
  rw [same]
  simp only [original43Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_21"]
  rw [dense_frame 1 "vlinalg_vector_norm_21" _ _ q offset outside]
#axiomsClean original43_frame_run

theorem original44_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original44.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_22" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original44Execution M initial).val := Option.some.inj (executed.symm.trans (original44Execution M initial).property)
  rw [same]
  simp only [original44Execution]
  rw [dense_frame 512 "vto_copy_22" _ _ q offset outside]
#axiomsClean original44_frame_run

theorem original45_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original45.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_22" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original45Execution M initial).val := Option.some.inj (executed.symm.trans (original45Execution M initial).property)
  rw [same]
  simp only [original45Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_22"]
  rw [dense_frame 1 "vlinalg_vector_norm_22" _ _ q offset outside]
#axiomsClean original45_frame_run

theorem original46_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original46.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_23" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original46Execution M initial).val := Option.some.inj (executed.symm.trans (original46Execution M initial).property)
  rw [same]
  simp only [original46Execution]
  rw [dense_frame 512 "vto_copy_23" _ _ q offset outside]
#axiomsClean original46_frame_run

theorem original47_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original47.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_23" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original47Execution M initial).val := Option.some.inj (executed.symm.trans (original47Execution M initial).property)
  rw [same]
  simp only [original47Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_23"]
  rw [dense_frame 1 "vlinalg_vector_norm_23" _ _ q offset outside]
#axiomsClean original47_frame_run

theorem original48_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original48.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_24" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original48Execution M initial).val := Option.some.inj (executed.symm.trans (original48Execution M initial).property)
  rw [same]
  simp only [original48Execution]
  rw [dense_frame 512 "vto_copy_24" _ _ q offset outside]
#axiomsClean original48_frame_run

theorem original49_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original49.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_24" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original49Execution M initial).val := Option.some.inj (executed.symm.trans (original49Execution M initial).property)
  rw [same]
  simp only [original49Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_24"]
  rw [dense_frame 1 "vlinalg_vector_norm_24" _ _ q offset outside]
#axiomsClean original49_frame_run

theorem original50_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original50.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_25" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original50Execution M initial).val := Option.some.inj (executed.symm.trans (original50Execution M initial).property)
  rw [same]
  simp only [original50Execution]
  rw [dense_frame 512 "vto_copy_25" _ _ q offset outside]
#axiomsClean original50_frame_run

theorem original51_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original51.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_25" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original51Execution M initial).val := Option.some.inj (executed.symm.trans (original51Execution M initial).property)
  rw [same]
  simp only [original51Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_25"]
  rw [dense_frame 1 "vlinalg_vector_norm_25" _ _ q offset outside]
#axiomsClean original51_frame_run

theorem original52_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original52.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_26" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original52Execution M initial).val := Option.some.inj (executed.symm.trans (original52Execution M initial).property)
  rw [same]
  simp only [original52Execution]
  rw [dense_frame 512 "vto_copy_26" _ _ q offset outside]
#axiomsClean original52_frame_run

theorem original53_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original53.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_26" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original53Execution M initial).val := Option.some.inj (executed.symm.trans (original53Execution M initial).property)
  rw [same]
  simp only [original53Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_26"]
  rw [dense_frame 1 "vlinalg_vector_norm_26" _ _ q offset outside]
#axiomsClean original53_frame_run

theorem original54_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original54.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_27" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original54Execution M initial).val := Option.some.inj (executed.symm.trans (original54Execution M initial).property)
  rw [same]
  simp only [original54Execution]
  rw [dense_frame 512 "vto_copy_27" _ _ q offset outside]
#axiomsClean original54_frame_run

theorem original55_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original55.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_27" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original55Execution M initial).val := Option.some.inj (executed.symm.trans (original55Execution M initial).property)
  rw [same]
  simp only [original55Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_27"]
  rw [dense_frame 1 "vlinalg_vector_norm_27" _ _ q offset outside]
#axiomsClean original55_frame_run

theorem original56_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original56.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_28" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original56Execution M initial).val := Option.some.inj (executed.symm.trans (original56Execution M initial).property)
  rw [same]
  simp only [original56Execution]
  rw [dense_frame 512 "vto_copy_28" _ _ q offset outside]
#axiomsClean original56_frame_run

theorem original57_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original57.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_28" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original57Execution M initial).val := Option.some.inj (executed.symm.trans (original57Execution M initial).property)
  rw [same]
  simp only [original57Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_28"]
  rw [dense_frame 1 "vlinalg_vector_norm_28" _ _ q offset outside]
#axiomsClean original57_frame_run

theorem original58_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original58.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_29" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original58Execution M initial).val := Option.some.inj (executed.symm.trans (original58Execution M initial).property)
  rw [same]
  simp only [original58Execution]
  rw [dense_frame 512 "vto_copy_29" _ _ q offset outside]
#axiomsClean original58_frame_run

theorem original59_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original59.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_29" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original59Execution M initial).val := Option.some.inj (executed.symm.trans (original59Execution M initial).property)
  rw [same]
  simp only [original59Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_29"]
  rw [dense_frame 1 "vlinalg_vector_norm_29" _ _ q offset outside]
#axiomsClean original59_frame_run

theorem original60_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original60.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_30" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original60Execution M initial).val := Option.some.inj (executed.symm.trans (original60Execution M initial).property)
  rw [same]
  simp only [original60Execution]
  rw [dense_frame 512 "vto_copy_30" _ _ q offset outside]
#axiomsClean original60_frame_run

theorem original61_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original61.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_30" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original61Execution M initial).val := Option.some.inj (executed.symm.trans (original61Execution M initial).property)
  rw [same]
  simp only [original61Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_30"]
  rw [dense_frame 1 "vlinalg_vector_norm_30" _ _ q offset outside]
#axiomsClean original61_frame_run

theorem original62_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original62.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_31" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original62Execution M initial).val := Option.some.inj (executed.symm.trans (original62Execution M initial).property)
  rw [same]
  simp only [original62Execution]
  rw [dense_frame 512 "vto_copy_31" _ _ q offset outside]
#axiomsClean original62_frame_run

theorem original63_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original63.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlinalg_vector_norm_31" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original63Execution M initial).val := Option.some.inj (executed.symm.trans (original63Execution M initial).property)
  rw [same]
  simp only [original63Execution]
  rw [singleton_scatter_zero "vlinalg_vector_norm_31"]
  rw [dense_frame 1 "vlinalg_vector_norm_31" _ _ q offset outside]
#axiomsClean original63_frame_run

theorem original64_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original64.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vstack" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original64Execution M initial).val := Option.some.inj (executed.symm.trans (original64Execution M initial).property)
  rw [same]
  simp only [original64Execution]
  rw [dense_frame 32 "vstack" _ _ q offset outside]
#axiomsClean original64_frame_run

theorem original65_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original65.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_32" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original65Execution M initial).val := Option.some.inj (executed.symm.trans (original65Execution M initial).property)
  rw [same]
  simp only [original65Execution]
  rw [dense_frame 32 "vto_copy_32" _ _ q offset outside]
#axiomsClean original65_frame_run

theorem original66_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) original66.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original66Execution M initial).val := Option.some.inj (executed.symm.trans (original66Execution M initial).property)
  rw [same]
  simp only [original66Execution]
  rw [dense_frame 32 "out" _ _ q offset outside]
#axiomsClean original66_frame_run

theorem candidate0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate0.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate0Execution M initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M initial).property)
  rw [same]
  simp only [candidate0Execution]
  rw [dense_frame 512 "candidate_vto_copy" _ _ q offset outside]
#axiomsClean candidate0_frame_run

theorem candidate1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate1.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_1" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate1Execution M initial).val := Option.some.inj (executed.symm.trans (candidate1Execution M initial).property)
  rw [same]
  simp only [candidate1Execution]
  rw [dense_frame 512 "candidate_vto_copy_1" _ _ q offset outside]
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate2.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_2" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate2Execution M initial).val := Option.some.inj (executed.symm.trans (candidate2Execution M initial).property)
  rw [same]
  simp only [candidate2Execution]
  rw [dense_frame 512 "candidate_vto_copy_2" _ _ q offset outside]
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate3.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_3" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate3Execution M initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M initial).property)
  rw [same]
  simp only [candidate3Execution]
  rw [dense_frame 512 "candidate_vto_copy_3" _ _ q offset outside]
#axiomsClean candidate3_frame_run

theorem candidate4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate4.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_4" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate4Execution M initial).val := Option.some.inj (executed.symm.trans (candidate4Execution M initial).property)
  rw [same]
  simp only [candidate4Execution]
  rw [dense_frame 512 "candidate_vto_copy_4" _ _ q offset outside]
#axiomsClean candidate4_frame_run

theorem candidate5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate5.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_5" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate5Execution M initial).val := Option.some.inj (executed.symm.trans (candidate5Execution M initial).property)
  rw [same]
  simp only [candidate5Execution]
  rw [dense_frame 512 "candidate_vto_copy_5" _ _ q offset outside]
#axiomsClean candidate5_frame_run

theorem candidate6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate6.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_6" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate6Execution M initial).val := Option.some.inj (executed.symm.trans (candidate6Execution M initial).property)
  rw [same]
  simp only [candidate6Execution]
  rw [dense_frame 512 "candidate_vto_copy_6" _ _ q offset outside]
#axiomsClean candidate6_frame_run

theorem candidate7_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate7.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_7" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate7Execution M initial).val := Option.some.inj (executed.symm.trans (candidate7Execution M initial).property)
  rw [same]
  simp only [candidate7Execution]
  rw [dense_frame 512 "candidate_vto_copy_7" _ _ q offset outside]
#axiomsClean candidate7_frame_run

theorem candidate8_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate8.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_8" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate8Execution M initial).val := Option.some.inj (executed.symm.trans (candidate8Execution M initial).property)
  rw [same]
  simp only [candidate8Execution]
  rw [dense_frame 512 "candidate_vto_copy_8" _ _ q offset outside]
#axiomsClean candidate8_frame_run

theorem candidate9_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate9.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_9" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate9Execution M initial).val := Option.some.inj (executed.symm.trans (candidate9Execution M initial).property)
  rw [same]
  simp only [candidate9Execution]
  rw [dense_frame 512 "candidate_vto_copy_9" _ _ q offset outside]
#axiomsClean candidate9_frame_run

theorem candidate10_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate10.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_10" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate10Execution M initial).val := Option.some.inj (executed.symm.trans (candidate10Execution M initial).property)
  rw [same]
  simp only [candidate10Execution]
  rw [dense_frame 512 "candidate_vto_copy_10" _ _ q offset outside]
#axiomsClean candidate10_frame_run

theorem candidate11_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate11.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_11" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate11Execution M initial).val := Option.some.inj (executed.symm.trans (candidate11Execution M initial).property)
  rw [same]
  simp only [candidate11Execution]
  rw [dense_frame 512 "candidate_vto_copy_11" _ _ q offset outside]
#axiomsClean candidate11_frame_run

theorem candidate12_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate12.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_12" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate12Execution M initial).val := Option.some.inj (executed.symm.trans (candidate12Execution M initial).property)
  rw [same]
  simp only [candidate12Execution]
  rw [dense_frame 512 "candidate_vto_copy_12" _ _ q offset outside]
#axiomsClean candidate12_frame_run

theorem candidate13_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate13.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_13" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate13Execution M initial).val := Option.some.inj (executed.symm.trans (candidate13Execution M initial).property)
  rw [same]
  simp only [candidate13Execution]
  rw [dense_frame 512 "candidate_vto_copy_13" _ _ q offset outside]
#axiomsClean candidate13_frame_run

theorem candidate14_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate14.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_14" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate14Execution M initial).val := Option.some.inj (executed.symm.trans (candidate14Execution M initial).property)
  rw [same]
  simp only [candidate14Execution]
  rw [dense_frame 512 "candidate_vto_copy_14" _ _ q offset outside]
#axiomsClean candidate14_frame_run

theorem candidate15_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate15.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_15" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate15Execution M initial).val := Option.some.inj (executed.symm.trans (candidate15Execution M initial).property)
  rw [same]
  simp only [candidate15Execution]
  rw [dense_frame 512 "candidate_vto_copy_15" _ _ q offset outside]
#axiomsClean candidate15_frame_run

theorem candidate16_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate16.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_16" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate16Execution M initial).val := Option.some.inj (executed.symm.trans (candidate16Execution M initial).property)
  rw [same]
  simp only [candidate16Execution]
  rw [dense_frame 512 "candidate_vto_copy_16" _ _ q offset outside]
#axiomsClean candidate16_frame_run

theorem candidate17_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate17.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_17" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate17Execution M initial).val := Option.some.inj (executed.symm.trans (candidate17Execution M initial).property)
  rw [same]
  simp only [candidate17Execution]
  rw [dense_frame 512 "candidate_vto_copy_17" _ _ q offset outside]
#axiomsClean candidate17_frame_run

theorem candidate18_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate18.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_18" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate18Execution M initial).val := Option.some.inj (executed.symm.trans (candidate18Execution M initial).property)
  rw [same]
  simp only [candidate18Execution]
  rw [dense_frame 512 "candidate_vto_copy_18" _ _ q offset outside]
#axiomsClean candidate18_frame_run

theorem candidate19_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate19.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_19" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate19Execution M initial).val := Option.some.inj (executed.symm.trans (candidate19Execution M initial).property)
  rw [same]
  simp only [candidate19Execution]
  rw [dense_frame 512 "candidate_vto_copy_19" _ _ q offset outside]
#axiomsClean candidate19_frame_run

theorem candidate20_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate20.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_20" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate20Execution M initial).val := Option.some.inj (executed.symm.trans (candidate20Execution M initial).property)
  rw [same]
  simp only [candidate20Execution]
  rw [dense_frame 512 "candidate_vto_copy_20" _ _ q offset outside]
#axiomsClean candidate20_frame_run

theorem candidate21_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate21.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_21" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate21Execution M initial).val := Option.some.inj (executed.symm.trans (candidate21Execution M initial).property)
  rw [same]
  simp only [candidate21Execution]
  rw [dense_frame 512 "candidate_vto_copy_21" _ _ q offset outside]
#axiomsClean candidate21_frame_run

theorem candidate22_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate22.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_22" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate22Execution M initial).val := Option.some.inj (executed.symm.trans (candidate22Execution M initial).property)
  rw [same]
  simp only [candidate22Execution]
  rw [dense_frame 512 "candidate_vto_copy_22" _ _ q offset outside]
#axiomsClean candidate22_frame_run

theorem candidate23_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate23.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_23" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate23Execution M initial).val := Option.some.inj (executed.symm.trans (candidate23Execution M initial).property)
  rw [same]
  simp only [candidate23Execution]
  rw [dense_frame 512 "candidate_vto_copy_23" _ _ q offset outside]
#axiomsClean candidate23_frame_run

theorem candidate24_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate24.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_24" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate24Execution M initial).val := Option.some.inj (executed.symm.trans (candidate24Execution M initial).property)
  rw [same]
  simp only [candidate24Execution]
  rw [dense_frame 512 "candidate_vto_copy_24" _ _ q offset outside]
#axiomsClean candidate24_frame_run

theorem candidate25_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate25.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_25" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate25Execution M initial).val := Option.some.inj (executed.symm.trans (candidate25Execution M initial).property)
  rw [same]
  simp only [candidate25Execution]
  rw [dense_frame 512 "candidate_vto_copy_25" _ _ q offset outside]
#axiomsClean candidate25_frame_run

theorem candidate26_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate26.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_26" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate26Execution M initial).val := Option.some.inj (executed.symm.trans (candidate26Execution M initial).property)
  rw [same]
  simp only [candidate26Execution]
  rw [dense_frame 512 "candidate_vto_copy_26" _ _ q offset outside]
#axiomsClean candidate26_frame_run

theorem candidate27_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate27.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_27" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate27Execution M initial).val := Option.some.inj (executed.symm.trans (candidate27Execution M initial).property)
  rw [same]
  simp only [candidate27Execution]
  rw [dense_frame 512 "candidate_vto_copy_27" _ _ q offset outside]
#axiomsClean candidate27_frame_run

theorem candidate28_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate28.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_28" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate28Execution M initial).val := Option.some.inj (executed.symm.trans (candidate28Execution M initial).property)
  rw [same]
  simp only [candidate28Execution]
  rw [dense_frame 512 "candidate_vto_copy_28" _ _ q offset outside]
#axiomsClean candidate28_frame_run

theorem candidate29_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate29.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_29" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate29Execution M initial).val := Option.some.inj (executed.symm.trans (candidate29Execution M initial).property)
  rw [same]
  simp only [candidate29Execution]
  rw [dense_frame 512 "candidate_vto_copy_29" _ _ q offset outside]
#axiomsClean candidate29_frame_run

theorem candidate30_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate30.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_30" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate30Execution M initial).val := Option.some.inj (executed.symm.trans (candidate30Execution M initial).property)
  rw [same]
  simp only [candidate30Execution]
  rw [dense_frame 512 "candidate_vto_copy_30" _ _ q offset outside]
#axiomsClean candidate30_frame_run

theorem candidate31_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate31.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_31" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate31Execution M initial).val := Option.some.inj (executed.symm.trans (candidate31Execution M initial).property)
  rw [same]
  simp only [candidate31Execution]
  rw [dense_frame 512 "candidate_vto_copy_31" _ _ q offset outside]
#axiomsClean candidate31_frame_run

theorem candidate32_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate32.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate32Execution M initial).val := Option.some.inj (executed.symm.trans (candidate32Execution M initial).property)
  rw [same]
  simp only [candidate32Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm" _ _ q offset outside]
#axiomsClean candidate32_frame_run

theorem candidate33_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate33.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_1" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate33Execution M initial).val := Option.some.inj (executed.symm.trans (candidate33Execution M initial).property)
  rw [same]
  simp only [candidate33Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_1"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_1" _ _ q offset outside]
#axiomsClean candidate33_frame_run

theorem candidate34_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate34.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_2" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate34Execution M initial).val := Option.some.inj (executed.symm.trans (candidate34Execution M initial).property)
  rw [same]
  simp only [candidate34Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_2"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_2" _ _ q offset outside]
#axiomsClean candidate34_frame_run

theorem candidate35_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate35.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_3" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate35Execution M initial).val := Option.some.inj (executed.symm.trans (candidate35Execution M initial).property)
  rw [same]
  simp only [candidate35Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_3"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_3" _ _ q offset outside]
#axiomsClean candidate35_frame_run

theorem candidate36_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate36.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_4" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate36Execution M initial).val := Option.some.inj (executed.symm.trans (candidate36Execution M initial).property)
  rw [same]
  simp only [candidate36Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_4"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_4" _ _ q offset outside]
#axiomsClean candidate36_frame_run

theorem candidate37_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate37.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_5" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate37Execution M initial).val := Option.some.inj (executed.symm.trans (candidate37Execution M initial).property)
  rw [same]
  simp only [candidate37Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_5"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_5" _ _ q offset outside]
#axiomsClean candidate37_frame_run

theorem candidate38_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate38.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_6" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate38Execution M initial).val := Option.some.inj (executed.symm.trans (candidate38Execution M initial).property)
  rw [same]
  simp only [candidate38Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_6"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_6" _ _ q offset outside]
#axiomsClean candidate38_frame_run

theorem candidate39_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate39.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_7" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate39Execution M initial).val := Option.some.inj (executed.symm.trans (candidate39Execution M initial).property)
  rw [same]
  simp only [candidate39Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_7"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_7" _ _ q offset outside]
#axiomsClean candidate39_frame_run

theorem candidate40_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate40.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_8" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate40Execution M initial).val := Option.some.inj (executed.symm.trans (candidate40Execution M initial).property)
  rw [same]
  simp only [candidate40Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_8"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_8" _ _ q offset outside]
#axiomsClean candidate40_frame_run

theorem candidate41_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate41.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_9" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate41Execution M initial).val := Option.some.inj (executed.symm.trans (candidate41Execution M initial).property)
  rw [same]
  simp only [candidate41Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_9"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_9" _ _ q offset outside]
#axiomsClean candidate41_frame_run

theorem candidate42_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate42.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_10" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate42Execution M initial).val := Option.some.inj (executed.symm.trans (candidate42Execution M initial).property)
  rw [same]
  simp only [candidate42Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_10"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_10" _ _ q offset outside]
#axiomsClean candidate42_frame_run

theorem candidate43_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate43.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_11" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate43Execution M initial).val := Option.some.inj (executed.symm.trans (candidate43Execution M initial).property)
  rw [same]
  simp only [candidate43Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_11"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_11" _ _ q offset outside]
#axiomsClean candidate43_frame_run

theorem candidate44_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate44.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_12" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate44Execution M initial).val := Option.some.inj (executed.symm.trans (candidate44Execution M initial).property)
  rw [same]
  simp only [candidate44Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_12"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_12" _ _ q offset outside]
#axiomsClean candidate44_frame_run

theorem candidate45_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate45.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_13" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate45Execution M initial).val := Option.some.inj (executed.symm.trans (candidate45Execution M initial).property)
  rw [same]
  simp only [candidate45Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_13"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_13" _ _ q offset outside]
#axiomsClean candidate45_frame_run

theorem candidate46_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate46.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_14" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate46Execution M initial).val := Option.some.inj (executed.symm.trans (candidate46Execution M initial).property)
  rw [same]
  simp only [candidate46Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_14"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_14" _ _ q offset outside]
#axiomsClean candidate46_frame_run

theorem candidate47_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate47.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_15" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate47Execution M initial).val := Option.some.inj (executed.symm.trans (candidate47Execution M initial).property)
  rw [same]
  simp only [candidate47Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_15"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_15" _ _ q offset outside]
#axiomsClean candidate47_frame_run

theorem candidate48_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate48.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_16" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate48Execution M initial).val := Option.some.inj (executed.symm.trans (candidate48Execution M initial).property)
  rw [same]
  simp only [candidate48Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_16"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_16" _ _ q offset outside]
#axiomsClean candidate48_frame_run

theorem candidate49_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate49.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_17" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate49Execution M initial).val := Option.some.inj (executed.symm.trans (candidate49Execution M initial).property)
  rw [same]
  simp only [candidate49Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_17"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_17" _ _ q offset outside]
#axiomsClean candidate49_frame_run

theorem candidate50_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate50.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_18" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate50Execution M initial).val := Option.some.inj (executed.symm.trans (candidate50Execution M initial).property)
  rw [same]
  simp only [candidate50Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_18"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_18" _ _ q offset outside]
#axiomsClean candidate50_frame_run

theorem candidate51_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate51.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_19" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate51Execution M initial).val := Option.some.inj (executed.symm.trans (candidate51Execution M initial).property)
  rw [same]
  simp only [candidate51Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_19"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_19" _ _ q offset outside]
#axiomsClean candidate51_frame_run

theorem candidate52_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate52.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_20" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate52Execution M initial).val := Option.some.inj (executed.symm.trans (candidate52Execution M initial).property)
  rw [same]
  simp only [candidate52Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_20"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_20" _ _ q offset outside]
#axiomsClean candidate52_frame_run

theorem candidate53_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate53.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_21" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate53Execution M initial).val := Option.some.inj (executed.symm.trans (candidate53Execution M initial).property)
  rw [same]
  simp only [candidate53Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_21"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_21" _ _ q offset outside]
#axiomsClean candidate53_frame_run

theorem candidate54_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate54.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_22" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate54Execution M initial).val := Option.some.inj (executed.symm.trans (candidate54Execution M initial).property)
  rw [same]
  simp only [candidate54Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_22"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_22" _ _ q offset outside]
#axiomsClean candidate54_frame_run

theorem candidate55_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate55.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_23" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate55Execution M initial).val := Option.some.inj (executed.symm.trans (candidate55Execution M initial).property)
  rw [same]
  simp only [candidate55Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_23"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_23" _ _ q offset outside]
#axiomsClean candidate55_frame_run

theorem candidate56_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate56.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_24" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate56Execution M initial).val := Option.some.inj (executed.symm.trans (candidate56Execution M initial).property)
  rw [same]
  simp only [candidate56Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_24"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_24" _ _ q offset outside]
#axiomsClean candidate56_frame_run

theorem candidate57_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate57.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_25" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate57Execution M initial).val := Option.some.inj (executed.symm.trans (candidate57Execution M initial).property)
  rw [same]
  simp only [candidate57Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_25"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_25" _ _ q offset outside]
#axiomsClean candidate57_frame_run

theorem candidate58_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate58.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_26" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate58Execution M initial).val := Option.some.inj (executed.symm.trans (candidate58Execution M initial).property)
  rw [same]
  simp only [candidate58Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_26"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_26" _ _ q offset outside]
#axiomsClean candidate58_frame_run

theorem candidate59_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate59.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_27" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate59Execution M initial).val := Option.some.inj (executed.symm.trans (candidate59Execution M initial).property)
  rw [same]
  simp only [candidate59Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_27"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_27" _ _ q offset outside]
#axiomsClean candidate59_frame_run

theorem candidate60_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate60.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_28" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate60Execution M initial).val := Option.some.inj (executed.symm.trans (candidate60Execution M initial).property)
  rw [same]
  simp only [candidate60Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_28"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_28" _ _ q offset outside]
#axiomsClean candidate60_frame_run

theorem candidate61_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate61.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_29" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate61Execution M initial).val := Option.some.inj (executed.symm.trans (candidate61Execution M initial).property)
  rw [same]
  simp only [candidate61Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_29"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_29" _ _ q offset outside]
#axiomsClean candidate61_frame_run

theorem candidate62_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate62.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_30" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate62Execution M initial).val := Option.some.inj (executed.symm.trans (candidate62Execution M initial).property)
  rw [same]
  simp only [candidate62Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_30"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_30" _ _ q offset outside]
#axiomsClean candidate62_frame_run

theorem candidate63_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate63.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vlinalg_vector_norm_31" ∨ 1≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate63Execution M initial).val := Option.some.inj (executed.symm.trans (candidate63Execution M initial).property)
  rw [same]
  simp only [candidate63Execution]
  rw [singleton_scatter_zero "candidate_vlinalg_vector_norm_31"]
  rw [dense_frame 1 "candidate_vlinalg_vector_norm_31" _ _ q offset outside]
#axiomsClean candidate63_frame_run

theorem candidate64_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate64.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vstack" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate64Execution M initial).val := Option.some.inj (executed.symm.trans (candidate64Execution M initial).property)
  rw [same]
  simp only [candidate64Execution]
  rw [dense_frame 32 "candidate_vstack" _ _ q offset outside]
#axiomsClean candidate64_frame_run

theorem candidate65_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate65.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_32" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate65Execution M initial).val := Option.some.inj (executed.symm.trans (candidate65Execution M initial).property)
  rw [same]
  simp only [candidate65Execution]
  rw [dense_frame 32 "candidate_vto_copy_32" _ _ q offset outside]
#axiomsClean candidate65_frame_run

theorem candidate66_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate66.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vcat" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate66Execution M initial).val := Option.some.inj (executed.symm.trans (candidate66Execution M initial).property)
  rw [same]
  simp only [candidate66Execution]
  rw [dense_frame 32 "candidate_vcat" _ _ q offset outside]
#axiomsClean candidate66_frame_run

theorem candidate67_frame_run {α : Type} [Inhabited α] (M : Algebra α) (initial final : State α)
    (executed : run (model M) candidate67.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 32≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate67Execution M initial).val := Option.some.inj (executed.symm.trans (candidate67Execution M initial).property)
  rw [same]
  simp only [candidate67Execution]
  rw [dense_frame 32 "out" _ _ q offset outside]
#axiomsClean candidate67_frame_run

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

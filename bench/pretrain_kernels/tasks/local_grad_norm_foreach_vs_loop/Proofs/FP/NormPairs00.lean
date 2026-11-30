import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Pairs
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Frames
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Traces
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem norm_pairs_00 {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (left : OriginalTrace M initial) (right : CandidateTrace M initial) :
    (∀ i : Fin 1, left.s1.mem "vlinalg_vector_norm" i.val=right.s32.mem "candidate_vlinalg_vector_norm" i.val) ∧
    (∀ i : Fin 1, left.s3.mem "vlinalg_vector_norm_1" i.val=right.s33.mem "candidate_vlinalg_vector_norm_1" i.val) ∧
    (∀ i : Fin 1, left.s5.mem "vlinalg_vector_norm_2" i.val=right.s34.mem "candidate_vlinalg_vector_norm_2" i.val) ∧
    (∀ i : Fin 1, left.s7.mem "vlinalg_vector_norm_3" i.val=right.s35.mem "candidate_vlinalg_vector_norm_3" i.val) ∧
    (∀ i : Fin 1, left.s9.mem "vlinalg_vector_norm_4" i.val=right.s36.mem "candidate_vlinalg_vector_norm_4" i.val) ∧
    (∀ i : Fin 1, left.s11.mem "vlinalg_vector_norm_5" i.val=right.s37.mem "candidate_vlinalg_vector_norm_5" i.val) ∧
    (∀ i : Fin 1, left.s13.mem "vlinalg_vector_norm_6" i.val=right.s38.mem "candidate_vlinalg_vector_norm_6" i.val) ∧
    (∀ i : Fin 1, left.s15.mem "vlinalg_vector_norm_7" i.val=right.s39.mem "candidate_vlinalg_vector_norm_7" i.val) := by
  have d0_0 : ∀ i : Fin 16384, initial.mem "input0" i.val=initial.mem "input0" i.val := by
    intro i
    try rfl
  have v0 : ∀ i : Fin 512, left.s0.mem "vto_copy" i.val=right.s0.mem "candidate_vto_copy" i.val := by
    intro i
    exact pair0_same_run M initial initial left.s0 right.s0 left.h0 right.h0 d0_0 i
  have d1_0 : ∀ i : Fin 512, left.s0.mem "vto_copy" i.val=right.s31.mem "candidate_vto_copy" i.val := by
    intro i
    rw [candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "candidate_vto_copy" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "candidate_vto_copy" i.val (Or.inl (by decide))]
    exact v0 i
  have v1 : ∀ i : Fin 1, left.s1.mem "vlinalg_vector_norm" i.val=right.s32.mem "candidate_vlinalg_vector_norm" i.val := by
    intro i
    exact pair1_same_run M left.s0 right.s31 left.s1 right.s32 left.h1 right.h32 d1_0 i
  have d2_0 : ∀ i : Fin 16384, left.s1.mem "input0" i.val=right.s0.mem "input0" i.val := by
    intro i
    rw [original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v2 : ∀ i : Fin 512, left.s2.mem "vto_copy_1" i.val=right.s1.mem "candidate_vto_copy_1" i.val := by
    intro i
    exact pair2_same_run M left.s1 right.s0 left.s2 right.s1 left.h2 right.h1 d2_0 i
  have d3_0 : ∀ i : Fin 512, left.s2.mem "vto_copy_1" i.val=right.s32.mem "candidate_vto_copy_1" i.val := by
    intro i
    rw [candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "candidate_vto_copy_1" i.val (Or.inl (by decide))]
    exact v2 i
  have v3 : ∀ i : Fin 1, left.s3.mem "vlinalg_vector_norm_1" i.val=right.s33.mem "candidate_vlinalg_vector_norm_1" i.val := by
    intro i
    exact pair3_same_run M left.s2 right.s32 left.s3 right.s33 left.h3 right.h33 d3_0 i
  have d4_0 : ∀ i : Fin 16384, left.s3.mem "input0" i.val=right.s1.mem "input0" i.val := by
    intro i
    rw [original3_frame_run M left.s2 left.s3 left.h3 "input0" i.val (Or.inl (by decide)),
      original2_frame_run M left.s1 left.s2 left.h2 "input0" i.val (Or.inl (by decide)),
      original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v4 : ∀ i : Fin 512, left.s4.mem "vto_copy_2" i.val=right.s2.mem "candidate_vto_copy_2" i.val := by
    intro i
    exact pair4_same_run M left.s3 right.s1 left.s4 right.s2 left.h4 right.h2 d4_0 i
  have d5_0 : ∀ i : Fin 512, left.s4.mem "vto_copy_2" i.val=right.s33.mem "candidate_vto_copy_2" i.val := by
    intro i
    rw [candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "candidate_vto_copy_2" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "candidate_vto_copy_2" i.val (Or.inl (by decide))]
    exact v4 i
  have v5 : ∀ i : Fin 1, left.s5.mem "vlinalg_vector_norm_2" i.val=right.s34.mem "candidate_vlinalg_vector_norm_2" i.val := by
    intro i
    exact pair5_same_run M left.s4 right.s33 left.s5 right.s34 left.h5 right.h34 d5_0 i
  have d6_0 : ∀ i : Fin 16384, left.s5.mem "input0" i.val=right.s2.mem "input0" i.val := by
    intro i
    rw [original5_frame_run M left.s4 left.s5 left.h5 "input0" i.val (Or.inl (by decide)),
      original4_frame_run M left.s3 left.s4 left.h4 "input0" i.val (Or.inl (by decide)),
      original3_frame_run M left.s2 left.s3 left.h3 "input0" i.val (Or.inl (by decide)),
      original2_frame_run M left.s1 left.s2 left.h2 "input0" i.val (Or.inl (by decide)),
      original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v6 : ∀ i : Fin 512, left.s6.mem "vto_copy_3" i.val=right.s3.mem "candidate_vto_copy_3" i.val := by
    intro i
    exact pair6_same_run M left.s5 right.s2 left.s6 right.s3 left.h6 right.h3 d6_0 i
  have d7_0 : ∀ i : Fin 512, left.s6.mem "vto_copy_3" i.val=right.s34.mem "candidate_vto_copy_3" i.val := by
    intro i
    rw [candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "candidate_vto_copy_3" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "candidate_vto_copy_3" i.val (Or.inl (by decide))]
    exact v6 i
  have v7 : ∀ i : Fin 1, left.s7.mem "vlinalg_vector_norm_3" i.val=right.s35.mem "candidate_vlinalg_vector_norm_3" i.val := by
    intro i
    exact pair7_same_run M left.s6 right.s34 left.s7 right.s35 left.h7 right.h35 d7_0 i
  have d8_0 : ∀ i : Fin 16384, left.s7.mem "input0" i.val=right.s3.mem "input0" i.val := by
    intro i
    rw [original7_frame_run M left.s6 left.s7 left.h7 "input0" i.val (Or.inl (by decide)),
      original6_frame_run M left.s5 left.s6 left.h6 "input0" i.val (Or.inl (by decide)),
      original5_frame_run M left.s4 left.s5 left.h5 "input0" i.val (Or.inl (by decide)),
      original4_frame_run M left.s3 left.s4 left.h4 "input0" i.val (Or.inl (by decide)),
      original3_frame_run M left.s2 left.s3 left.h3 "input0" i.val (Or.inl (by decide)),
      original2_frame_run M left.s1 left.s2 left.h2 "input0" i.val (Or.inl (by decide)),
      original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v8 : ∀ i : Fin 512, left.s8.mem "vto_copy_4" i.val=right.s4.mem "candidate_vto_copy_4" i.val := by
    intro i
    exact pair8_same_run M left.s7 right.s3 left.s8 right.s4 left.h8 right.h4 d8_0 i
  have d9_0 : ∀ i : Fin 512, left.s8.mem "vto_copy_4" i.val=right.s35.mem "candidate_vto_copy_4" i.val := by
    intro i
    rw [candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "candidate_vto_copy_4" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "candidate_vto_copy_4" i.val (Or.inl (by decide))]
    exact v8 i
  have v9 : ∀ i : Fin 1, left.s9.mem "vlinalg_vector_norm_4" i.val=right.s36.mem "candidate_vlinalg_vector_norm_4" i.val := by
    intro i
    exact pair9_same_run M left.s8 right.s35 left.s9 right.s36 left.h9 right.h36 d9_0 i
  have d10_0 : ∀ i : Fin 16384, left.s9.mem "input0" i.val=right.s4.mem "input0" i.val := by
    intro i
    rw [original9_frame_run M left.s8 left.s9 left.h9 "input0" i.val (Or.inl (by decide)),
      original8_frame_run M left.s7 left.s8 left.h8 "input0" i.val (Or.inl (by decide)),
      original7_frame_run M left.s6 left.s7 left.h7 "input0" i.val (Or.inl (by decide)),
      original6_frame_run M left.s5 left.s6 left.h6 "input0" i.val (Or.inl (by decide)),
      original5_frame_run M left.s4 left.s5 left.h5 "input0" i.val (Or.inl (by decide)),
      original4_frame_run M left.s3 left.s4 left.h4 "input0" i.val (Or.inl (by decide)),
      original3_frame_run M left.s2 left.s3 left.h3 "input0" i.val (Or.inl (by decide)),
      original2_frame_run M left.s1 left.s2 left.h2 "input0" i.val (Or.inl (by decide)),
      original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v10 : ∀ i : Fin 512, left.s10.mem "vto_copy_5" i.val=right.s5.mem "candidate_vto_copy_5" i.val := by
    intro i
    exact pair10_same_run M left.s9 right.s4 left.s10 right.s5 left.h10 right.h5 d10_0 i
  have d11_0 : ∀ i : Fin 512, left.s10.mem "vto_copy_5" i.val=right.s36.mem "candidate_vto_copy_5" i.val := by
    intro i
    rw [candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy_5" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "candidate_vto_copy_5" i.val (Or.inl (by decide))]
    exact v10 i
  have v11 : ∀ i : Fin 1, left.s11.mem "vlinalg_vector_norm_5" i.val=right.s37.mem "candidate_vlinalg_vector_norm_5" i.val := by
    intro i
    exact pair11_same_run M left.s10 right.s36 left.s11 right.s37 left.h11 right.h37 d11_0 i
  have d12_0 : ∀ i : Fin 16384, left.s11.mem "input0" i.val=right.s5.mem "input0" i.val := by
    intro i
    rw [original11_frame_run M left.s10 left.s11 left.h11 "input0" i.val (Or.inl (by decide)),
      original10_frame_run M left.s9 left.s10 left.h10 "input0" i.val (Or.inl (by decide)),
      original9_frame_run M left.s8 left.s9 left.h9 "input0" i.val (Or.inl (by decide)),
      original8_frame_run M left.s7 left.s8 left.h8 "input0" i.val (Or.inl (by decide)),
      original7_frame_run M left.s6 left.s7 left.h7 "input0" i.val (Or.inl (by decide)),
      original6_frame_run M left.s5 left.s6 left.h6 "input0" i.val (Or.inl (by decide)),
      original5_frame_run M left.s4 left.s5 left.h5 "input0" i.val (Or.inl (by decide)),
      original4_frame_run M left.s3 left.s4 left.h4 "input0" i.val (Or.inl (by decide)),
      original3_frame_run M left.s2 left.s3 left.h3 "input0" i.val (Or.inl (by decide)),
      original2_frame_run M left.s1 left.s2 left.h2 "input0" i.val (Or.inl (by decide)),
      original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v12 : ∀ i : Fin 512, left.s12.mem "vto_copy_6" i.val=right.s6.mem "candidate_vto_copy_6" i.val := by
    intro i
    exact pair12_same_run M left.s11 right.s5 left.s12 right.s6 left.h12 right.h6 d12_0 i
  have d13_0 : ∀ i : Fin 512, left.s12.mem "vto_copy_6" i.val=right.s37.mem "candidate_vto_copy_6" i.val := by
    intro i
    rw [candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_6" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "candidate_vto_copy_6" i.val (Or.inl (by decide))]
    exact v12 i
  have v13 : ∀ i : Fin 1, left.s13.mem "vlinalg_vector_norm_6" i.val=right.s38.mem "candidate_vlinalg_vector_norm_6" i.val := by
    intro i
    exact pair13_same_run M left.s12 right.s37 left.s13 right.s38 left.h13 right.h38 d13_0 i
  have d14_0 : ∀ i : Fin 16384, left.s13.mem "input0" i.val=right.s6.mem "input0" i.val := by
    intro i
    rw [original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
      original12_frame_run M left.s11 left.s12 left.h12 "input0" i.val (Or.inl (by decide)),
      original11_frame_run M left.s10 left.s11 left.h11 "input0" i.val (Or.inl (by decide)),
      original10_frame_run M left.s9 left.s10 left.h10 "input0" i.val (Or.inl (by decide)),
      original9_frame_run M left.s8 left.s9 left.h9 "input0" i.val (Or.inl (by decide)),
      original8_frame_run M left.s7 left.s8 left.h8 "input0" i.val (Or.inl (by decide)),
      original7_frame_run M left.s6 left.s7 left.h7 "input0" i.val (Or.inl (by decide)),
      original6_frame_run M left.s5 left.s6 left.h6 "input0" i.val (Or.inl (by decide)),
      original5_frame_run M left.s4 left.s5 left.h5 "input0" i.val (Or.inl (by decide)),
      original4_frame_run M left.s3 left.s4 left.h4 "input0" i.val (Or.inl (by decide)),
      original3_frame_run M left.s2 left.s3 left.h3 "input0" i.val (Or.inl (by decide)),
      original2_frame_run M left.s1 left.s2 left.h2 "input0" i.val (Or.inl (by decide)),
      original1_frame_run M left.s0 left.s1 left.h1 "input0" i.val (Or.inl (by decide)),
      original0_frame_run M initial left.s0 left.h0 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v14 : ∀ i : Fin 512, left.s14.mem "vto_copy_7" i.val=right.s7.mem "candidate_vto_copy_7" i.val := by
    intro i
    exact pair14_same_run M left.s13 right.s6 left.s14 right.s7 left.h14 right.h7 d14_0 i
  have d15_0 : ∀ i : Fin 512, left.s14.mem "vto_copy_7" i.val=right.s38.mem "candidate_vto_copy_7" i.val := by
    intro i
    rw [candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_7" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "candidate_vto_copy_7" i.val (Or.inl (by decide))]
    exact v14 i
  have v15 : ∀ i : Fin 1, left.s15.mem "vlinalg_vector_norm_7" i.val=right.s39.mem "candidate_vlinalg_vector_norm_7" i.val := by
    intro i
    exact pair15_same_run M left.s14 right.s38 left.s15 right.s39 left.h15 right.h39 d15_0 i
  exact ⟨v1, v3, v5, v7, v9, v11, v13, v15⟩
#axiomsClean norm_pairs_00

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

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

theorem norm_pairs_08 {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (left : OriginalTrace M initial) (right : CandidateTrace M initial) :
    (∀ i : Fin 1, left.s17.mem "vlinalg_vector_norm_8" i.val=right.s40.mem "candidate_vlinalg_vector_norm_8" i.val) ∧
    (∀ i : Fin 1, left.s19.mem "vlinalg_vector_norm_9" i.val=right.s41.mem "candidate_vlinalg_vector_norm_9" i.val) ∧
    (∀ i : Fin 1, left.s21.mem "vlinalg_vector_norm_10" i.val=right.s42.mem "candidate_vlinalg_vector_norm_10" i.val) ∧
    (∀ i : Fin 1, left.s23.mem "vlinalg_vector_norm_11" i.val=right.s43.mem "candidate_vlinalg_vector_norm_11" i.val) ∧
    (∀ i : Fin 1, left.s25.mem "vlinalg_vector_norm_12" i.val=right.s44.mem "candidate_vlinalg_vector_norm_12" i.val) ∧
    (∀ i : Fin 1, left.s27.mem "vlinalg_vector_norm_13" i.val=right.s45.mem "candidate_vlinalg_vector_norm_13" i.val) ∧
    (∀ i : Fin 1, left.s29.mem "vlinalg_vector_norm_14" i.val=right.s46.mem "candidate_vlinalg_vector_norm_14" i.val) ∧
    (∀ i : Fin 1, left.s31.mem "vlinalg_vector_norm_15" i.val=right.s47.mem "candidate_vlinalg_vector_norm_15" i.val) := by
  have d16_0 : ∀ i : Fin 16384, left.s15.mem "input0" i.val=right.s7.mem "input0" i.val := by
    intro i
    rw [original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v16 : ∀ i : Fin 512, left.s16.mem "vto_copy_8" i.val=right.s8.mem "candidate_vto_copy_8" i.val := by
    intro i
    exact pair16_same_run M left.s15 right.s7 left.s16 right.s8 left.h16 right.h8 d16_0 i
  have d17_0 : ∀ i : Fin 512, left.s16.mem "vto_copy_8" i.val=right.s39.mem "candidate_vto_copy_8" i.val := by
    intro i
    rw [candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_8" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "candidate_vto_copy_8" i.val (Or.inl (by decide))]
    exact v16 i
  have v17 : ∀ i : Fin 1, left.s17.mem "vlinalg_vector_norm_8" i.val=right.s40.mem "candidate_vlinalg_vector_norm_8" i.val := by
    intro i
    exact pair17_same_run M left.s16 right.s39 left.s17 right.s40 left.h17 right.h40 d17_0 i
  have d18_0 : ∀ i : Fin 16384, left.s17.mem "input0" i.val=right.s8.mem "input0" i.val := by
    intro i
    rw [original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v18 : ∀ i : Fin 512, left.s18.mem "vto_copy_9" i.val=right.s9.mem "candidate_vto_copy_9" i.val := by
    intro i
    exact pair18_same_run M left.s17 right.s8 left.s18 right.s9 left.h18 right.h9 d18_0 i
  have d19_0 : ∀ i : Fin 512, left.s18.mem "vto_copy_9" i.val=right.s40.mem "candidate_vto_copy_9" i.val := by
    intro i
    rw [candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_9" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "candidate_vto_copy_9" i.val (Or.inl (by decide))]
    exact v18 i
  have v19 : ∀ i : Fin 1, left.s19.mem "vlinalg_vector_norm_9" i.val=right.s41.mem "candidate_vlinalg_vector_norm_9" i.val := by
    intro i
    exact pair19_same_run M left.s18 right.s40 left.s19 right.s41 left.h19 right.h41 d19_0 i
  have d20_0 : ∀ i : Fin 16384, left.s19.mem "input0" i.val=right.s9.mem "input0" i.val := by
    intro i
    rw [original19_frame_run M left.s18 left.s19 left.h19 "input0" i.val (Or.inl (by decide)),
      original18_frame_run M left.s17 left.s18 left.h18 "input0" i.val (Or.inl (by decide)),
      original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate9_frame_run M right.s8 right.s9 right.h9 "input0" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v20 : ∀ i : Fin 512, left.s20.mem "vto_copy_10" i.val=right.s10.mem "candidate_vto_copy_10" i.val := by
    intro i
    exact pair20_same_run M left.s19 right.s9 left.s20 right.s10 left.h20 right.h10 d20_0 i
  have d21_0 : ∀ i : Fin 512, left.s20.mem "vto_copy_10" i.val=right.s41.mem "candidate_vto_copy_10" i.val := by
    intro i
    rw [candidate41_frame_run M right.s40 right.s41 right.h41 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_10" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "candidate_vto_copy_10" i.val (Or.inl (by decide))]
    exact v20 i
  have v21 : ∀ i : Fin 1, left.s21.mem "vlinalg_vector_norm_10" i.val=right.s42.mem "candidate_vlinalg_vector_norm_10" i.val := by
    intro i
    exact pair21_same_run M left.s20 right.s41 left.s21 right.s42 left.h21 right.h42 d21_0 i
  have d22_0 : ∀ i : Fin 16384, left.s21.mem "input0" i.val=right.s10.mem "input0" i.val := by
    intro i
    rw [original21_frame_run M left.s20 left.s21 left.h21 "input0" i.val (Or.inl (by decide)),
      original20_frame_run M left.s19 left.s20 left.h20 "input0" i.val (Or.inl (by decide)),
      original19_frame_run M left.s18 left.s19 left.h19 "input0" i.val (Or.inl (by decide)),
      original18_frame_run M left.s17 left.s18 left.h18 "input0" i.val (Or.inl (by decide)),
      original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate10_frame_run M right.s9 right.s10 right.h10 "input0" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "input0" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v22 : ∀ i : Fin 512, left.s22.mem "vto_copy_11" i.val=right.s11.mem "candidate_vto_copy_11" i.val := by
    intro i
    exact pair22_same_run M left.s21 right.s10 left.s22 right.s11 left.h22 right.h11 d22_0 i
  have d23_0 : ∀ i : Fin 512, left.s22.mem "vto_copy_11" i.val=right.s42.mem "candidate_vto_copy_11" i.val := by
    intro i
    rw [candidate42_frame_run M right.s41 right.s42 right.h42 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate41_frame_run M right.s40 right.s41 right.h41 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_11" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "candidate_vto_copy_11" i.val (Or.inl (by decide))]
    exact v22 i
  have v23 : ∀ i : Fin 1, left.s23.mem "vlinalg_vector_norm_11" i.val=right.s43.mem "candidate_vlinalg_vector_norm_11" i.val := by
    intro i
    exact pair23_same_run M left.s22 right.s42 left.s23 right.s43 left.h23 right.h43 d23_0 i
  have d24_0 : ∀ i : Fin 16384, left.s23.mem "input0" i.val=right.s11.mem "input0" i.val := by
    intro i
    rw [original23_frame_run M left.s22 left.s23 left.h23 "input0" i.val (Or.inl (by decide)),
      original22_frame_run M left.s21 left.s22 left.h22 "input0" i.val (Or.inl (by decide)),
      original21_frame_run M left.s20 left.s21 left.h21 "input0" i.val (Or.inl (by decide)),
      original20_frame_run M left.s19 left.s20 left.h20 "input0" i.val (Or.inl (by decide)),
      original19_frame_run M left.s18 left.s19 left.h19 "input0" i.val (Or.inl (by decide)),
      original18_frame_run M left.s17 left.s18 left.h18 "input0" i.val (Or.inl (by decide)),
      original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate11_frame_run M right.s10 right.s11 right.h11 "input0" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "input0" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "input0" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v24 : ∀ i : Fin 512, left.s24.mem "vto_copy_12" i.val=right.s12.mem "candidate_vto_copy_12" i.val := by
    intro i
    exact pair24_same_run M left.s23 right.s11 left.s24 right.s12 left.h24 right.h12 d24_0 i
  have d25_0 : ∀ i : Fin 512, left.s24.mem "vto_copy_12" i.val=right.s43.mem "candidate_vto_copy_12" i.val := by
    intro i
    rw [candidate43_frame_run M right.s42 right.s43 right.h43 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate42_frame_run M right.s41 right.s42 right.h42 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate41_frame_run M right.s40 right.s41 right.h41 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_12" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "candidate_vto_copy_12" i.val (Or.inl (by decide))]
    exact v24 i
  have v25 : ∀ i : Fin 1, left.s25.mem "vlinalg_vector_norm_12" i.val=right.s44.mem "candidate_vlinalg_vector_norm_12" i.val := by
    intro i
    exact pair25_same_run M left.s24 right.s43 left.s25 right.s44 left.h25 right.h44 d25_0 i
  have d26_0 : ∀ i : Fin 16384, left.s25.mem "input0" i.val=right.s12.mem "input0" i.val := by
    intro i
    rw [original25_frame_run M left.s24 left.s25 left.h25 "input0" i.val (Or.inl (by decide)),
      original24_frame_run M left.s23 left.s24 left.h24 "input0" i.val (Or.inl (by decide)),
      original23_frame_run M left.s22 left.s23 left.h23 "input0" i.val (Or.inl (by decide)),
      original22_frame_run M left.s21 left.s22 left.h22 "input0" i.val (Or.inl (by decide)),
      original21_frame_run M left.s20 left.s21 left.h21 "input0" i.val (Or.inl (by decide)),
      original20_frame_run M left.s19 left.s20 left.h20 "input0" i.val (Or.inl (by decide)),
      original19_frame_run M left.s18 left.s19 left.h19 "input0" i.val (Or.inl (by decide)),
      original18_frame_run M left.s17 left.s18 left.h18 "input0" i.val (Or.inl (by decide)),
      original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate12_frame_run M right.s11 right.s12 right.h12 "input0" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "input0" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "input0" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "input0" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v26 : ∀ i : Fin 512, left.s26.mem "vto_copy_13" i.val=right.s13.mem "candidate_vto_copy_13" i.val := by
    intro i
    exact pair26_same_run M left.s25 right.s12 left.s26 right.s13 left.h26 right.h13 d26_0 i
  have d27_0 : ∀ i : Fin 512, left.s26.mem "vto_copy_13" i.val=right.s44.mem "candidate_vto_copy_13" i.val := by
    intro i
    rw [candidate44_frame_run M right.s43 right.s44 right.h44 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate43_frame_run M right.s42 right.s43 right.h43 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate42_frame_run M right.s41 right.s42 right.h42 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate41_frame_run M right.s40 right.s41 right.h41 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_13" i.val (Or.inl (by decide)),
      candidate14_frame_run M right.s13 right.s14 right.h14 "candidate_vto_copy_13" i.val (Or.inl (by decide))]
    exact v26 i
  have v27 : ∀ i : Fin 1, left.s27.mem "vlinalg_vector_norm_13" i.val=right.s45.mem "candidate_vlinalg_vector_norm_13" i.val := by
    intro i
    exact pair27_same_run M left.s26 right.s44 left.s27 right.s45 left.h27 right.h45 d27_0 i
  have d28_0 : ∀ i : Fin 16384, left.s27.mem "input0" i.val=right.s13.mem "input0" i.val := by
    intro i
    rw [original27_frame_run M left.s26 left.s27 left.h27 "input0" i.val (Or.inl (by decide)),
      original26_frame_run M left.s25 left.s26 left.h26 "input0" i.val (Or.inl (by decide)),
      original25_frame_run M left.s24 left.s25 left.h25 "input0" i.val (Or.inl (by decide)),
      original24_frame_run M left.s23 left.s24 left.h24 "input0" i.val (Or.inl (by decide)),
      original23_frame_run M left.s22 left.s23 left.h23 "input0" i.val (Or.inl (by decide)),
      original22_frame_run M left.s21 left.s22 left.h22 "input0" i.val (Or.inl (by decide)),
      original21_frame_run M left.s20 left.s21 left.h21 "input0" i.val (Or.inl (by decide)),
      original20_frame_run M left.s19 left.s20 left.h20 "input0" i.val (Or.inl (by decide)),
      original19_frame_run M left.s18 left.s19 left.h19 "input0" i.val (Or.inl (by decide)),
      original18_frame_run M left.s17 left.s18 left.h18 "input0" i.val (Or.inl (by decide)),
      original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate13_frame_run M right.s12 right.s13 right.h13 "input0" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "input0" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "input0" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "input0" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "input0" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v28 : ∀ i : Fin 512, left.s28.mem "vto_copy_14" i.val=right.s14.mem "candidate_vto_copy_14" i.val := by
    intro i
    exact pair28_same_run M left.s27 right.s13 left.s28 right.s14 left.h28 right.h14 d28_0 i
  have d29_0 : ∀ i : Fin 512, left.s28.mem "vto_copy_14" i.val=right.s45.mem "candidate_vto_copy_14" i.val := by
    intro i
    rw [candidate45_frame_run M right.s44 right.s45 right.h45 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate44_frame_run M right.s43 right.s44 right.h44 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate43_frame_run M right.s42 right.s43 right.h43 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate42_frame_run M right.s41 right.s42 right.h42 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate41_frame_run M right.s40 right.s41 right.h41 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_14" i.val (Or.inl (by decide)),
      candidate15_frame_run M right.s14 right.s15 right.h15 "candidate_vto_copy_14" i.val (Or.inl (by decide))]
    exact v28 i
  have v29 : ∀ i : Fin 1, left.s29.mem "vlinalg_vector_norm_14" i.val=right.s46.mem "candidate_vlinalg_vector_norm_14" i.val := by
    intro i
    exact pair29_same_run M left.s28 right.s45 left.s29 right.s46 left.h29 right.h46 d29_0 i
  have d30_0 : ∀ i : Fin 16384, left.s29.mem "input0" i.val=right.s14.mem "input0" i.val := by
    intro i
    rw [original29_frame_run M left.s28 left.s29 left.h29 "input0" i.val (Or.inl (by decide)),
      original28_frame_run M left.s27 left.s28 left.h28 "input0" i.val (Or.inl (by decide)),
      original27_frame_run M left.s26 left.s27 left.h27 "input0" i.val (Or.inl (by decide)),
      original26_frame_run M left.s25 left.s26 left.h26 "input0" i.val (Or.inl (by decide)),
      original25_frame_run M left.s24 left.s25 left.h25 "input0" i.val (Or.inl (by decide)),
      original24_frame_run M left.s23 left.s24 left.h24 "input0" i.val (Or.inl (by decide)),
      original23_frame_run M left.s22 left.s23 left.h23 "input0" i.val (Or.inl (by decide)),
      original22_frame_run M left.s21 left.s22 left.h22 "input0" i.val (Or.inl (by decide)),
      original21_frame_run M left.s20 left.s21 left.h21 "input0" i.val (Or.inl (by decide)),
      original20_frame_run M left.s19 left.s20 left.h20 "input0" i.val (Or.inl (by decide)),
      original19_frame_run M left.s18 left.s19 left.h19 "input0" i.val (Or.inl (by decide)),
      original18_frame_run M left.s17 left.s18 left.h18 "input0" i.val (Or.inl (by decide)),
      original17_frame_run M left.s16 left.s17 left.h17 "input0" i.val (Or.inl (by decide)),
      original16_frame_run M left.s15 left.s16 left.h16 "input0" i.val (Or.inl (by decide)),
      original15_frame_run M left.s14 left.s15 left.h15 "input0" i.val (Or.inl (by decide)),
      original14_frame_run M left.s13 left.s14 left.h14 "input0" i.val (Or.inl (by decide)),
      original13_frame_run M left.s12 left.s13 left.h13 "input0" i.val (Or.inl (by decide)),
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
      candidate14_frame_run M right.s13 right.s14 right.h14 "input0" i.val (Or.inl (by decide)),
      candidate13_frame_run M right.s12 right.s13 right.h13 "input0" i.val (Or.inl (by decide)),
      candidate12_frame_run M right.s11 right.s12 right.h12 "input0" i.val (Or.inl (by decide)),
      candidate11_frame_run M right.s10 right.s11 right.h11 "input0" i.val (Or.inl (by decide)),
      candidate10_frame_run M right.s9 right.s10 right.h10 "input0" i.val (Or.inl (by decide)),
      candidate9_frame_run M right.s8 right.s9 right.h9 "input0" i.val (Or.inl (by decide)),
      candidate8_frame_run M right.s7 right.s8 right.h8 "input0" i.val (Or.inl (by decide)),
      candidate7_frame_run M right.s6 right.s7 right.h7 "input0" i.val (Or.inl (by decide)),
      candidate6_frame_run M right.s5 right.s6 right.h6 "input0" i.val (Or.inl (by decide)),
      candidate5_frame_run M right.s4 right.s5 right.h5 "input0" i.val (Or.inl (by decide)),
      candidate4_frame_run M right.s3 right.s4 right.h4 "input0" i.val (Or.inl (by decide)),
      candidate3_frame_run M right.s2 right.s3 right.h3 "input0" i.val (Or.inl (by decide)),
      candidate2_frame_run M right.s1 right.s2 right.h2 "input0" i.val (Or.inl (by decide)),
      candidate1_frame_run M right.s0 right.s1 right.h1 "input0" i.val (Or.inl (by decide)),
      candidate0_frame_run M initial right.s0 right.h0 "input0" i.val (Or.inl (by decide))]
    try rfl
  have v30 : ∀ i : Fin 512, left.s30.mem "vto_copy_15" i.val=right.s15.mem "candidate_vto_copy_15" i.val := by
    intro i
    exact pair30_same_run M left.s29 right.s14 left.s30 right.s15 left.h30 right.h15 d30_0 i
  have d31_0 : ∀ i : Fin 512, left.s30.mem "vto_copy_15" i.val=right.s46.mem "candidate_vto_copy_15" i.val := by
    intro i
    rw [candidate46_frame_run M right.s45 right.s46 right.h46 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate45_frame_run M right.s44 right.s45 right.h45 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate44_frame_run M right.s43 right.s44 right.h44 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate43_frame_run M right.s42 right.s43 right.h43 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate42_frame_run M right.s41 right.s42 right.h42 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate41_frame_run M right.s40 right.s41 right.h41 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate40_frame_run M right.s39 right.s40 right.h40 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate39_frame_run M right.s38 right.s39 right.h39 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate38_frame_run M right.s37 right.s38 right.h38 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate37_frame_run M right.s36 right.s37 right.h37 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate36_frame_run M right.s35 right.s36 right.h36 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate35_frame_run M right.s34 right.s35 right.h35 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate34_frame_run M right.s33 right.s34 right.h34 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate33_frame_run M right.s32 right.s33 right.h33 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate32_frame_run M right.s31 right.s32 right.h32 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate31_frame_run M right.s30 right.s31 right.h31 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate30_frame_run M right.s29 right.s30 right.h30 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate29_frame_run M right.s28 right.s29 right.h29 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate28_frame_run M right.s27 right.s28 right.h28 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate27_frame_run M right.s26 right.s27 right.h27 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate26_frame_run M right.s25 right.s26 right.h26 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate25_frame_run M right.s24 right.s25 right.h25 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate24_frame_run M right.s23 right.s24 right.h24 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate23_frame_run M right.s22 right.s23 right.h23 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate22_frame_run M right.s21 right.s22 right.h22 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate21_frame_run M right.s20 right.s21 right.h21 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate20_frame_run M right.s19 right.s20 right.h20 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate19_frame_run M right.s18 right.s19 right.h19 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate18_frame_run M right.s17 right.s18 right.h18 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate17_frame_run M right.s16 right.s17 right.h17 "candidate_vto_copy_15" i.val (Or.inl (by decide)),
      candidate16_frame_run M right.s15 right.s16 right.h16 "candidate_vto_copy_15" i.val (Or.inl (by decide))]
    exact v30 i
  have v31 : ∀ i : Fin 1, left.s31.mem "vlinalg_vector_norm_15" i.val=right.s47.mem "candidate_vlinalg_vector_norm_15" i.val := by
    intro i
    exact pair31_same_run M left.s30 right.s46 left.s31 right.s47 left.h31 right.h47 d31_0 i
  exact ⟨v17, v19, v21, v23, v25, v27, v29, v31⟩
#axiomsClean norm_pairs_08

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

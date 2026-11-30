import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Frames
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Traces
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original_trace_frame {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : OriginalTrace M initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vto_copy" ∨ 512≤offset)
    (h1 : q≠"vlinalg_vector_norm" ∨ 1≤offset)
    (h2 : q≠"vto_copy_1" ∨ 512≤offset)
    (h3 : q≠"vlinalg_vector_norm_1" ∨ 1≤offset)
    (h4 : q≠"vto_copy_2" ∨ 512≤offset)
    (h5 : q≠"vlinalg_vector_norm_2" ∨ 1≤offset)
    (h6 : q≠"vto_copy_3" ∨ 512≤offset)
    (h7 : q≠"vlinalg_vector_norm_3" ∨ 1≤offset)
    (h8 : q≠"vto_copy_4" ∨ 512≤offset)
    (h9 : q≠"vlinalg_vector_norm_4" ∨ 1≤offset)
    (h10 : q≠"vto_copy_5" ∨ 512≤offset)
    (h11 : q≠"vlinalg_vector_norm_5" ∨ 1≤offset)
    (h12 : q≠"vto_copy_6" ∨ 512≤offset)
    (h13 : q≠"vlinalg_vector_norm_6" ∨ 1≤offset)
    (h14 : q≠"vto_copy_7" ∨ 512≤offset)
    (h15 : q≠"vlinalg_vector_norm_7" ∨ 1≤offset)
    (h16 : q≠"vto_copy_8" ∨ 512≤offset)
    (h17 : q≠"vlinalg_vector_norm_8" ∨ 1≤offset)
    (h18 : q≠"vto_copy_9" ∨ 512≤offset)
    (h19 : q≠"vlinalg_vector_norm_9" ∨ 1≤offset)
    (h20 : q≠"vto_copy_10" ∨ 512≤offset)
    (h21 : q≠"vlinalg_vector_norm_10" ∨ 1≤offset)
    (h22 : q≠"vto_copy_11" ∨ 512≤offset)
    (h23 : q≠"vlinalg_vector_norm_11" ∨ 1≤offset)
    (h24 : q≠"vto_copy_12" ∨ 512≤offset)
    (h25 : q≠"vlinalg_vector_norm_12" ∨ 1≤offset)
    (h26 : q≠"vto_copy_13" ∨ 512≤offset)
    (h27 : q≠"vlinalg_vector_norm_13" ∨ 1≤offset)
    (h28 : q≠"vto_copy_14" ∨ 512≤offset)
    (h29 : q≠"vlinalg_vector_norm_14" ∨ 1≤offset)
    (h30 : q≠"vto_copy_15" ∨ 512≤offset)
    (h31 : q≠"vlinalg_vector_norm_15" ∨ 1≤offset)
    (h32 : q≠"vto_copy_16" ∨ 512≤offset)
    (h33 : q≠"vlinalg_vector_norm_16" ∨ 1≤offset)
    (h34 : q≠"vto_copy_17" ∨ 512≤offset)
    (h35 : q≠"vlinalg_vector_norm_17" ∨ 1≤offset)
    (h36 : q≠"vto_copy_18" ∨ 512≤offset)
    (h37 : q≠"vlinalg_vector_norm_18" ∨ 1≤offset)
    (h38 : q≠"vto_copy_19" ∨ 512≤offset)
    (h39 : q≠"vlinalg_vector_norm_19" ∨ 1≤offset)
    (h40 : q≠"vto_copy_20" ∨ 512≤offset)
    (h41 : q≠"vlinalg_vector_norm_20" ∨ 1≤offset)
    (h42 : q≠"vto_copy_21" ∨ 512≤offset)
    (h43 : q≠"vlinalg_vector_norm_21" ∨ 1≤offset)
    (h44 : q≠"vto_copy_22" ∨ 512≤offset)
    (h45 : q≠"vlinalg_vector_norm_22" ∨ 1≤offset)
    (h46 : q≠"vto_copy_23" ∨ 512≤offset)
    (h47 : q≠"vlinalg_vector_norm_23" ∨ 1≤offset)
    (h48 : q≠"vto_copy_24" ∨ 512≤offset)
    (h49 : q≠"vlinalg_vector_norm_24" ∨ 1≤offset)
    (h50 : q≠"vto_copy_25" ∨ 512≤offset)
    (h51 : q≠"vlinalg_vector_norm_25" ∨ 1≤offset)
    (h52 : q≠"vto_copy_26" ∨ 512≤offset)
    (h53 : q≠"vlinalg_vector_norm_26" ∨ 1≤offset)
    (h54 : q≠"vto_copy_27" ∨ 512≤offset)
    (h55 : q≠"vlinalg_vector_norm_27" ∨ 1≤offset)
    (h56 : q≠"vto_copy_28" ∨ 512≤offset)
    (h57 : q≠"vlinalg_vector_norm_28" ∨ 1≤offset)
    (h58 : q≠"vto_copy_29" ∨ 512≤offset)
    (h59 : q≠"vlinalg_vector_norm_29" ∨ 1≤offset)
    (h60 : q≠"vto_copy_30" ∨ 512≤offset)
    (h61 : q≠"vlinalg_vector_norm_30" ∨ 1≤offset)
    (h62 : q≠"vto_copy_31" ∨ 512≤offset)
    (h63 : q≠"vlinalg_vector_norm_31" ∨ 1≤offset)
    (h64 : q≠"vstack" ∨ 32≤offset)
    (h65 : q≠"vto_copy_32" ∨ 32≤offset)
    (h66 : q≠"out" ∨ 32≤offset)
    : t.s66.mem q offset=initial.mem q offset := by
  rw [original66_frame_run M t.s65 t.s66 t.h66 q offset h66,
    original65_frame_run M t.s64 t.s65 t.h65 q offset h65,
    original64_frame_run M t.s63 t.s64 t.h64 q offset h64,
    original63_frame_run M t.s62 t.s63 t.h63 q offset h63,
    original62_frame_run M t.s61 t.s62 t.h62 q offset h62,
    original61_frame_run M t.s60 t.s61 t.h61 q offset h61,
    original60_frame_run M t.s59 t.s60 t.h60 q offset h60,
    original59_frame_run M t.s58 t.s59 t.h59 q offset h59,
    original58_frame_run M t.s57 t.s58 t.h58 q offset h58,
    original57_frame_run M t.s56 t.s57 t.h57 q offset h57,
    original56_frame_run M t.s55 t.s56 t.h56 q offset h56,
    original55_frame_run M t.s54 t.s55 t.h55 q offset h55,
    original54_frame_run M t.s53 t.s54 t.h54 q offset h54,
    original53_frame_run M t.s52 t.s53 t.h53 q offset h53,
    original52_frame_run M t.s51 t.s52 t.h52 q offset h52,
    original51_frame_run M t.s50 t.s51 t.h51 q offset h51,
    original50_frame_run M t.s49 t.s50 t.h50 q offset h50,
    original49_frame_run M t.s48 t.s49 t.h49 q offset h49,
    original48_frame_run M t.s47 t.s48 t.h48 q offset h48,
    original47_frame_run M t.s46 t.s47 t.h47 q offset h47,
    original46_frame_run M t.s45 t.s46 t.h46 q offset h46,
    original45_frame_run M t.s44 t.s45 t.h45 q offset h45,
    original44_frame_run M t.s43 t.s44 t.h44 q offset h44,
    original43_frame_run M t.s42 t.s43 t.h43 q offset h43,
    original42_frame_run M t.s41 t.s42 t.h42 q offset h42,
    original41_frame_run M t.s40 t.s41 t.h41 q offset h41,
    original40_frame_run M t.s39 t.s40 t.h40 q offset h40,
    original39_frame_run M t.s38 t.s39 t.h39 q offset h39,
    original38_frame_run M t.s37 t.s38 t.h38 q offset h38,
    original37_frame_run M t.s36 t.s37 t.h37 q offset h37,
    original36_frame_run M t.s35 t.s36 t.h36 q offset h36,
    original35_frame_run M t.s34 t.s35 t.h35 q offset h35,
    original34_frame_run M t.s33 t.s34 t.h34 q offset h34,
    original33_frame_run M t.s32 t.s33 t.h33 q offset h33,
    original32_frame_run M t.s31 t.s32 t.h32 q offset h32,
    original31_frame_run M t.s30 t.s31 t.h31 q offset h31,
    original30_frame_run M t.s29 t.s30 t.h30 q offset h30,
    original29_frame_run M t.s28 t.s29 t.h29 q offset h29,
    original28_frame_run M t.s27 t.s28 t.h28 q offset h28,
    original27_frame_run M t.s26 t.s27 t.h27 q offset h27,
    original26_frame_run M t.s25 t.s26 t.h26 q offset h26,
    original25_frame_run M t.s24 t.s25 t.h25 q offset h25,
    original24_frame_run M t.s23 t.s24 t.h24 q offset h24,
    original23_frame_run M t.s22 t.s23 t.h23 q offset h23,
    original22_frame_run M t.s21 t.s22 t.h22 q offset h22,
    original21_frame_run M t.s20 t.s21 t.h21 q offset h21,
    original20_frame_run M t.s19 t.s20 t.h20 q offset h20,
    original19_frame_run M t.s18 t.s19 t.h19 q offset h19,
    original18_frame_run M t.s17 t.s18 t.h18 q offset h18,
    original17_frame_run M t.s16 t.s17 t.h17 q offset h17,
    original16_frame_run M t.s15 t.s16 t.h16 q offset h16,
    original15_frame_run M t.s14 t.s15 t.h15 q offset h15,
    original14_frame_run M t.s13 t.s14 t.h14 q offset h14,
    original13_frame_run M t.s12 t.s13 t.h13 q offset h13,
    original12_frame_run M t.s11 t.s12 t.h12 q offset h12,
    original11_frame_run M t.s10 t.s11 t.h11 q offset h11,
    original10_frame_run M t.s9 t.s10 t.h10 q offset h10,
    original9_frame_run M t.s8 t.s9 t.h9 q offset h9,
    original8_frame_run M t.s7 t.s8 t.h8 q offset h8,
    original7_frame_run M t.s6 t.s7 t.h7 q offset h7,
    original6_frame_run M t.s5 t.s6 t.h6 q offset h6,
    original5_frame_run M t.s4 t.s5 t.h5 q offset h5,
    original4_frame_run M t.s3 t.s4 t.h4 q offset h4,
    original3_frame_run M t.s2 t.s3 t.h3 q offset h3,
    original2_frame_run M t.s1 t.s2 t.h2 q offset h2,
    original1_frame_run M t.s0 t.s1 t.h1 q offset h1,
    original0_frame_run M initial t.s0 t.h0 q offset h0]
#axiomsClean original_trace_frame

theorem candidate_trace_frame {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_vto_copy" ∨ 512≤offset)
    (h1 : q≠"candidate_vto_copy_1" ∨ 512≤offset)
    (h2 : q≠"candidate_vto_copy_2" ∨ 512≤offset)
    (h3 : q≠"candidate_vto_copy_3" ∨ 512≤offset)
    (h4 : q≠"candidate_vto_copy_4" ∨ 512≤offset)
    (h5 : q≠"candidate_vto_copy_5" ∨ 512≤offset)
    (h6 : q≠"candidate_vto_copy_6" ∨ 512≤offset)
    (h7 : q≠"candidate_vto_copy_7" ∨ 512≤offset)
    (h8 : q≠"candidate_vto_copy_8" ∨ 512≤offset)
    (h9 : q≠"candidate_vto_copy_9" ∨ 512≤offset)
    (h10 : q≠"candidate_vto_copy_10" ∨ 512≤offset)
    (h11 : q≠"candidate_vto_copy_11" ∨ 512≤offset)
    (h12 : q≠"candidate_vto_copy_12" ∨ 512≤offset)
    (h13 : q≠"candidate_vto_copy_13" ∨ 512≤offset)
    (h14 : q≠"candidate_vto_copy_14" ∨ 512≤offset)
    (h15 : q≠"candidate_vto_copy_15" ∨ 512≤offset)
    (h16 : q≠"candidate_vto_copy_16" ∨ 512≤offset)
    (h17 : q≠"candidate_vto_copy_17" ∨ 512≤offset)
    (h18 : q≠"candidate_vto_copy_18" ∨ 512≤offset)
    (h19 : q≠"candidate_vto_copy_19" ∨ 512≤offset)
    (h20 : q≠"candidate_vto_copy_20" ∨ 512≤offset)
    (h21 : q≠"candidate_vto_copy_21" ∨ 512≤offset)
    (h22 : q≠"candidate_vto_copy_22" ∨ 512≤offset)
    (h23 : q≠"candidate_vto_copy_23" ∨ 512≤offset)
    (h24 : q≠"candidate_vto_copy_24" ∨ 512≤offset)
    (h25 : q≠"candidate_vto_copy_25" ∨ 512≤offset)
    (h26 : q≠"candidate_vto_copy_26" ∨ 512≤offset)
    (h27 : q≠"candidate_vto_copy_27" ∨ 512≤offset)
    (h28 : q≠"candidate_vto_copy_28" ∨ 512≤offset)
    (h29 : q≠"candidate_vto_copy_29" ∨ 512≤offset)
    (h30 : q≠"candidate_vto_copy_30" ∨ 512≤offset)
    (h31 : q≠"candidate_vto_copy_31" ∨ 512≤offset)
    (h32 : q≠"candidate_vlinalg_vector_norm" ∨ 1≤offset)
    (h33 : q≠"candidate_vlinalg_vector_norm_1" ∨ 1≤offset)
    (h34 : q≠"candidate_vlinalg_vector_norm_2" ∨ 1≤offset)
    (h35 : q≠"candidate_vlinalg_vector_norm_3" ∨ 1≤offset)
    (h36 : q≠"candidate_vlinalg_vector_norm_4" ∨ 1≤offset)
    (h37 : q≠"candidate_vlinalg_vector_norm_5" ∨ 1≤offset)
    (h38 : q≠"candidate_vlinalg_vector_norm_6" ∨ 1≤offset)
    (h39 : q≠"candidate_vlinalg_vector_norm_7" ∨ 1≤offset)
    (h40 : q≠"candidate_vlinalg_vector_norm_8" ∨ 1≤offset)
    (h41 : q≠"candidate_vlinalg_vector_norm_9" ∨ 1≤offset)
    (h42 : q≠"candidate_vlinalg_vector_norm_10" ∨ 1≤offset)
    (h43 : q≠"candidate_vlinalg_vector_norm_11" ∨ 1≤offset)
    (h44 : q≠"candidate_vlinalg_vector_norm_12" ∨ 1≤offset)
    (h45 : q≠"candidate_vlinalg_vector_norm_13" ∨ 1≤offset)
    (h46 : q≠"candidate_vlinalg_vector_norm_14" ∨ 1≤offset)
    (h47 : q≠"candidate_vlinalg_vector_norm_15" ∨ 1≤offset)
    (h48 : q≠"candidate_vlinalg_vector_norm_16" ∨ 1≤offset)
    (h49 : q≠"candidate_vlinalg_vector_norm_17" ∨ 1≤offset)
    (h50 : q≠"candidate_vlinalg_vector_norm_18" ∨ 1≤offset)
    (h51 : q≠"candidate_vlinalg_vector_norm_19" ∨ 1≤offset)
    (h52 : q≠"candidate_vlinalg_vector_norm_20" ∨ 1≤offset)
    (h53 : q≠"candidate_vlinalg_vector_norm_21" ∨ 1≤offset)
    (h54 : q≠"candidate_vlinalg_vector_norm_22" ∨ 1≤offset)
    (h55 : q≠"candidate_vlinalg_vector_norm_23" ∨ 1≤offset)
    (h56 : q≠"candidate_vlinalg_vector_norm_24" ∨ 1≤offset)
    (h57 : q≠"candidate_vlinalg_vector_norm_25" ∨ 1≤offset)
    (h58 : q≠"candidate_vlinalg_vector_norm_26" ∨ 1≤offset)
    (h59 : q≠"candidate_vlinalg_vector_norm_27" ∨ 1≤offset)
    (h60 : q≠"candidate_vlinalg_vector_norm_28" ∨ 1≤offset)
    (h61 : q≠"candidate_vlinalg_vector_norm_29" ∨ 1≤offset)
    (h62 : q≠"candidate_vlinalg_vector_norm_30" ∨ 1≤offset)
    (h63 : q≠"candidate_vlinalg_vector_norm_31" ∨ 1≤offset)
    (h64 : q≠"candidate_vstack" ∨ 32≤offset)
    (h65 : q≠"candidate_vto_copy_32" ∨ 32≤offset)
    (h66 : q≠"candidate_vcat" ∨ 32≤offset)
    (h67 : q≠"out" ∨ 32≤offset)
    : t.s67.mem q offset=initial.mem q offset := by
  rw [candidate67_frame_run M t.s66 t.s67 t.h67 q offset h67,
    candidate66_frame_run M t.s65 t.s66 t.h66 q offset h66,
    candidate65_frame_run M t.s64 t.s65 t.h65 q offset h65,
    candidate64_frame_run M t.s63 t.s64 t.h64 q offset h64,
    candidate63_frame_run M t.s62 t.s63 t.h63 q offset h63,
    candidate62_frame_run M t.s61 t.s62 t.h62 q offset h62,
    candidate61_frame_run M t.s60 t.s61 t.h61 q offset h61,
    candidate60_frame_run M t.s59 t.s60 t.h60 q offset h60,
    candidate59_frame_run M t.s58 t.s59 t.h59 q offset h59,
    candidate58_frame_run M t.s57 t.s58 t.h58 q offset h58,
    candidate57_frame_run M t.s56 t.s57 t.h57 q offset h57,
    candidate56_frame_run M t.s55 t.s56 t.h56 q offset h56,
    candidate55_frame_run M t.s54 t.s55 t.h55 q offset h55,
    candidate54_frame_run M t.s53 t.s54 t.h54 q offset h54,
    candidate53_frame_run M t.s52 t.s53 t.h53 q offset h53,
    candidate52_frame_run M t.s51 t.s52 t.h52 q offset h52,
    candidate51_frame_run M t.s50 t.s51 t.h51 q offset h51,
    candidate50_frame_run M t.s49 t.s50 t.h50 q offset h50,
    candidate49_frame_run M t.s48 t.s49 t.h49 q offset h49,
    candidate48_frame_run M t.s47 t.s48 t.h48 q offset h48,
    candidate47_frame_run M t.s46 t.s47 t.h47 q offset h47,
    candidate46_frame_run M t.s45 t.s46 t.h46 q offset h46,
    candidate45_frame_run M t.s44 t.s45 t.h45 q offset h45,
    candidate44_frame_run M t.s43 t.s44 t.h44 q offset h44,
    candidate43_frame_run M t.s42 t.s43 t.h43 q offset h43,
    candidate42_frame_run M t.s41 t.s42 t.h42 q offset h42,
    candidate41_frame_run M t.s40 t.s41 t.h41 q offset h41,
    candidate40_frame_run M t.s39 t.s40 t.h40 q offset h40,
    candidate39_frame_run M t.s38 t.s39 t.h39 q offset h39,
    candidate38_frame_run M t.s37 t.s38 t.h38 q offset h38,
    candidate37_frame_run M t.s36 t.s37 t.h37 q offset h37,
    candidate36_frame_run M t.s35 t.s36 t.h36 q offset h36,
    candidate35_frame_run M t.s34 t.s35 t.h35 q offset h35,
    candidate34_frame_run M t.s33 t.s34 t.h34 q offset h34,
    candidate33_frame_run M t.s32 t.s33 t.h33 q offset h33,
    candidate32_frame_run M t.s31 t.s32 t.h32 q offset h32,
    candidate31_frame_run M t.s30 t.s31 t.h31 q offset h31,
    candidate30_frame_run M t.s29 t.s30 t.h30 q offset h30,
    candidate29_frame_run M t.s28 t.s29 t.h29 q offset h29,
    candidate28_frame_run M t.s27 t.s28 t.h28 q offset h28,
    candidate27_frame_run M t.s26 t.s27 t.h27 q offset h27,
    candidate26_frame_run M t.s25 t.s26 t.h26 q offset h26,
    candidate25_frame_run M t.s24 t.s25 t.h25 q offset h25,
    candidate24_frame_run M t.s23 t.s24 t.h24 q offset h24,
    candidate23_frame_run M t.s22 t.s23 t.h23 q offset h23,
    candidate22_frame_run M t.s21 t.s22 t.h22 q offset h22,
    candidate21_frame_run M t.s20 t.s21 t.h21 q offset h21,
    candidate20_frame_run M t.s19 t.s20 t.h20 q offset h20,
    candidate19_frame_run M t.s18 t.s19 t.h19 q offset h19,
    candidate18_frame_run M t.s17 t.s18 t.h18 q offset h18,
    candidate17_frame_run M t.s16 t.s17 t.h17 q offset h17,
    candidate16_frame_run M t.s15 t.s16 t.h16 q offset h16,
    candidate15_frame_run M t.s14 t.s15 t.h15 q offset h15,
    candidate14_frame_run M t.s13 t.s14 t.h14 q offset h14,
    candidate13_frame_run M t.s12 t.s13 t.h13 q offset h13,
    candidate12_frame_run M t.s11 t.s12 t.h12 q offset h12,
    candidate11_frame_run M t.s10 t.s11 t.h11 q offset h11,
    candidate10_frame_run M t.s9 t.s10 t.h10 q offset h10,
    candidate9_frame_run M t.s8 t.s9 t.h9 q offset h9,
    candidate8_frame_run M t.s7 t.s8 t.h8 q offset h8,
    candidate7_frame_run M t.s6 t.s7 t.h7 q offset h7,
    candidate6_frame_run M t.s5 t.s6 t.h6 q offset h6,
    candidate5_frame_run M t.s4 t.s5 t.h5 q offset h5,
    candidate4_frame_run M t.s3 t.s4 t.h4 q offset h4,
    candidate3_frame_run M t.s2 t.s3 t.h3 q offset h3,
    candidate2_frame_run M t.s1 t.s2 t.h2 q offset h2,
    candidate1_frame_run M t.s0 t.s1 t.h1 q offset h1,
    candidate0_frame_run M initial t.s0 t.h0 q offset h0]
#axiomsClean candidate_trace_frame

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

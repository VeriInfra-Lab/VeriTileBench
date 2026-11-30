import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Stages
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure OriginalTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  s6 : State α
  s7 : State α
  s8 : State α
  s9 : State α
  s10 : State α
  s11 : State α
  s12 : State α
  s13 : State α
  s14 : State α
  s15 : State α
  s16 : State α
  s17 : State α
  s18 : State α
  s19 : State α
  s20 : State α
  s21 : State α
  s22 : State α
  s23 : State α
  s24 : State α
  s25 : State α
  s26 : State α
  s27 : State α
  s28 : State α
  s29 : State α
  s30 : State α
  s31 : State α
  s32 : State α
  s33 : State α
  s34 : State α
  s35 : State α
  s36 : State α
  s37 : State α
  s38 : State α
  s39 : State α
  s40 : State α
  s41 : State α
  s42 : State α
  s43 : State α
  s44 : State α
  s45 : State α
  s46 : State α
  s47 : State α
  s48 : State α
  s49 : State α
  s50 : State α
  s51 : State α
  s52 : State α
  s53 : State α
  s54 : State α
  s55 : State α
  s56 : State α
  s57 : State α
  s58 : State α
  s59 : State α
  s60 : State α
  s61 : State α
  s62 : State α
  s63 : State α
  s64 : State α
  s65 : State α
  s66 : State α
  h0 : run (model M) original0.surfaceBody initial=some s0
  h1 : run (model M) original1.surfaceBody s0=some s1
  h2 : run (model M) original2.surfaceBody s1=some s2
  h3 : run (model M) original3.surfaceBody s2=some s3
  h4 : run (model M) original4.surfaceBody s3=some s4
  h5 : run (model M) original5.surfaceBody s4=some s5
  h6 : run (model M) original6.surfaceBody s5=some s6
  h7 : run (model M) original7.surfaceBody s6=some s7
  h8 : run (model M) original8.surfaceBody s7=some s8
  h9 : run (model M) original9.surfaceBody s8=some s9
  h10 : run (model M) original10.surfaceBody s9=some s10
  h11 : run (model M) original11.surfaceBody s10=some s11
  h12 : run (model M) original12.surfaceBody s11=some s12
  h13 : run (model M) original13.surfaceBody s12=some s13
  h14 : run (model M) original14.surfaceBody s13=some s14
  h15 : run (model M) original15.surfaceBody s14=some s15
  h16 : run (model M) original16.surfaceBody s15=some s16
  h17 : run (model M) original17.surfaceBody s16=some s17
  h18 : run (model M) original18.surfaceBody s17=some s18
  h19 : run (model M) original19.surfaceBody s18=some s19
  h20 : run (model M) original20.surfaceBody s19=some s20
  h21 : run (model M) original21.surfaceBody s20=some s21
  h22 : run (model M) original22.surfaceBody s21=some s22
  h23 : run (model M) original23.surfaceBody s22=some s23
  h24 : run (model M) original24.surfaceBody s23=some s24
  h25 : run (model M) original25.surfaceBody s24=some s25
  h26 : run (model M) original26.surfaceBody s25=some s26
  h27 : run (model M) original27.surfaceBody s26=some s27
  h28 : run (model M) original28.surfaceBody s27=some s28
  h29 : run (model M) original29.surfaceBody s28=some s29
  h30 : run (model M) original30.surfaceBody s29=some s30
  h31 : run (model M) original31.surfaceBody s30=some s31
  h32 : run (model M) original32.surfaceBody s31=some s32
  h33 : run (model M) original33.surfaceBody s32=some s33
  h34 : run (model M) original34.surfaceBody s33=some s34
  h35 : run (model M) original35.surfaceBody s34=some s35
  h36 : run (model M) original36.surfaceBody s35=some s36
  h37 : run (model M) original37.surfaceBody s36=some s37
  h38 : run (model M) original38.surfaceBody s37=some s38
  h39 : run (model M) original39.surfaceBody s38=some s39
  h40 : run (model M) original40.surfaceBody s39=some s40
  h41 : run (model M) original41.surfaceBody s40=some s41
  h42 : run (model M) original42.surfaceBody s41=some s42
  h43 : run (model M) original43.surfaceBody s42=some s43
  h44 : run (model M) original44.surfaceBody s43=some s44
  h45 : run (model M) original45.surfaceBody s44=some s45
  h46 : run (model M) original46.surfaceBody s45=some s46
  h47 : run (model M) original47.surfaceBody s46=some s47
  h48 : run (model M) original48.surfaceBody s47=some s48
  h49 : run (model M) original49.surfaceBody s48=some s49
  h50 : run (model M) original50.surfaceBody s49=some s50
  h51 : run (model M) original51.surfaceBody s50=some s51
  h52 : run (model M) original52.surfaceBody s51=some s52
  h53 : run (model M) original53.surfaceBody s52=some s53
  h54 : run (model M) original54.surfaceBody s53=some s54
  h55 : run (model M) original55.surfaceBody s54=some s55
  h56 : run (model M) original56.surfaceBody s55=some s56
  h57 : run (model M) original57.surfaceBody s56=some s57
  h58 : run (model M) original58.surfaceBody s57=some s58
  h59 : run (model M) original59.surfaceBody s58=some s59
  h60 : run (model M) original60.surfaceBody s59=some s60
  h61 : run (model M) original61.surfaceBody s60=some s61
  h62 : run (model M) original62.surfaceBody s61=some s62
  h63 : run (model M) original63.surfaceBody s62=some s63
  h64 : run (model M) original64.surfaceBody s63=some s64
  h65 : run (model M) original65.surfaceBody s64=some s65
  h66 : run (model M) original66.surfaceBody s65=some s66

def originalTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) : OriginalTrace M initial := by
  obtain ⟨s0,h0⟩ := original0Execution M initial
  obtain ⟨s1,h1⟩ := original1Execution M s0
  obtain ⟨s2,h2⟩ := original2Execution M s1
  obtain ⟨s3,h3⟩ := original3Execution M s2
  obtain ⟨s4,h4⟩ := original4Execution M s3
  obtain ⟨s5,h5⟩ := original5Execution M s4
  obtain ⟨s6,h6⟩ := original6Execution M s5
  obtain ⟨s7,h7⟩ := original7Execution M s6
  obtain ⟨s8,h8⟩ := original8Execution M s7
  obtain ⟨s9,h9⟩ := original9Execution M s8
  obtain ⟨s10,h10⟩ := original10Execution M s9
  obtain ⟨s11,h11⟩ := original11Execution M s10
  obtain ⟨s12,h12⟩ := original12Execution M s11
  obtain ⟨s13,h13⟩ := original13Execution M s12
  obtain ⟨s14,h14⟩ := original14Execution M s13
  obtain ⟨s15,h15⟩ := original15Execution M s14
  obtain ⟨s16,h16⟩ := original16Execution M s15
  obtain ⟨s17,h17⟩ := original17Execution M s16
  obtain ⟨s18,h18⟩ := original18Execution M s17
  obtain ⟨s19,h19⟩ := original19Execution M s18
  obtain ⟨s20,h20⟩ := original20Execution M s19
  obtain ⟨s21,h21⟩ := original21Execution M s20
  obtain ⟨s22,h22⟩ := original22Execution M s21
  obtain ⟨s23,h23⟩ := original23Execution M s22
  obtain ⟨s24,h24⟩ := original24Execution M s23
  obtain ⟨s25,h25⟩ := original25Execution M s24
  obtain ⟨s26,h26⟩ := original26Execution M s25
  obtain ⟨s27,h27⟩ := original27Execution M s26
  obtain ⟨s28,h28⟩ := original28Execution M s27
  obtain ⟨s29,h29⟩ := original29Execution M s28
  obtain ⟨s30,h30⟩ := original30Execution M s29
  obtain ⟨s31,h31⟩ := original31Execution M s30
  obtain ⟨s32,h32⟩ := original32Execution M s31
  obtain ⟨s33,h33⟩ := original33Execution M s32
  obtain ⟨s34,h34⟩ := original34Execution M s33
  obtain ⟨s35,h35⟩ := original35Execution M s34
  obtain ⟨s36,h36⟩ := original36Execution M s35
  obtain ⟨s37,h37⟩ := original37Execution M s36
  obtain ⟨s38,h38⟩ := original38Execution M s37
  obtain ⟨s39,h39⟩ := original39Execution M s38
  obtain ⟨s40,h40⟩ := original40Execution M s39
  obtain ⟨s41,h41⟩ := original41Execution M s40
  obtain ⟨s42,h42⟩ := original42Execution M s41
  obtain ⟨s43,h43⟩ := original43Execution M s42
  obtain ⟨s44,h44⟩ := original44Execution M s43
  obtain ⟨s45,h45⟩ := original45Execution M s44
  obtain ⟨s46,h46⟩ := original46Execution M s45
  obtain ⟨s47,h47⟩ := original47Execution M s46
  obtain ⟨s48,h48⟩ := original48Execution M s47
  obtain ⟨s49,h49⟩ := original49Execution M s48
  obtain ⟨s50,h50⟩ := original50Execution M s49
  obtain ⟨s51,h51⟩ := original51Execution M s50
  obtain ⟨s52,h52⟩ := original52Execution M s51
  obtain ⟨s53,h53⟩ := original53Execution M s52
  obtain ⟨s54,h54⟩ := original54Execution M s53
  obtain ⟨s55,h55⟩ := original55Execution M s54
  obtain ⟨s56,h56⟩ := original56Execution M s55
  obtain ⟨s57,h57⟩ := original57Execution M s56
  obtain ⟨s58,h58⟩ := original58Execution M s57
  obtain ⟨s59,h59⟩ := original59Execution M s58
  obtain ⟨s60,h60⟩ := original60Execution M s59
  obtain ⟨s61,h61⟩ := original61Execution M s60
  obtain ⟨s62,h62⟩ := original62Execution M s61
  obtain ⟨s63,h63⟩ := original63Execution M s62
  obtain ⟨s64,h64⟩ := original64Execution M s63
  obtain ⟨s65,h65⟩ := original65Execution M s64
  obtain ⟨s66,h66⟩ := original66Execution M s65
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66⟩

theorem original_trace_run {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) (t : OriginalTrace M initial) :
    run (model M) originalSource.surfaceBody initial=some t.s66 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  rw [run_append,t.h7]
  simp only [Option.bind_some]
  rw [run_append,t.h8]
  simp only [Option.bind_some]
  rw [run_append,t.h9]
  simp only [Option.bind_some]
  rw [run_append,t.h10]
  simp only [Option.bind_some]
  rw [run_append,t.h11]
  simp only [Option.bind_some]
  rw [run_append,t.h12]
  simp only [Option.bind_some]
  rw [run_append,t.h13]
  simp only [Option.bind_some]
  rw [run_append,t.h14]
  simp only [Option.bind_some]
  rw [run_append,t.h15]
  simp only [Option.bind_some]
  rw [run_append,t.h16]
  simp only [Option.bind_some]
  rw [run_append,t.h17]
  simp only [Option.bind_some]
  rw [run_append,t.h18]
  simp only [Option.bind_some]
  rw [run_append,t.h19]
  simp only [Option.bind_some]
  rw [run_append,t.h20]
  simp only [Option.bind_some]
  rw [run_append,t.h21]
  simp only [Option.bind_some]
  rw [run_append,t.h22]
  simp only [Option.bind_some]
  rw [run_append,t.h23]
  simp only [Option.bind_some]
  rw [run_append,t.h24]
  simp only [Option.bind_some]
  rw [run_append,t.h25]
  simp only [Option.bind_some]
  rw [run_append,t.h26]
  simp only [Option.bind_some]
  rw [run_append,t.h27]
  simp only [Option.bind_some]
  rw [run_append,t.h28]
  simp only [Option.bind_some]
  rw [run_append,t.h29]
  simp only [Option.bind_some]
  rw [run_append,t.h30]
  simp only [Option.bind_some]
  rw [run_append,t.h31]
  simp only [Option.bind_some]
  rw [run_append,t.h32]
  simp only [Option.bind_some]
  rw [run_append,t.h33]
  simp only [Option.bind_some]
  rw [run_append,t.h34]
  simp only [Option.bind_some]
  rw [run_append,t.h35]
  simp only [Option.bind_some]
  rw [run_append,t.h36]
  simp only [Option.bind_some]
  rw [run_append,t.h37]
  simp only [Option.bind_some]
  rw [run_append,t.h38]
  simp only [Option.bind_some]
  rw [run_append,t.h39]
  simp only [Option.bind_some]
  rw [run_append,t.h40]
  simp only [Option.bind_some]
  rw [run_append,t.h41]
  simp only [Option.bind_some]
  rw [run_append,t.h42]
  simp only [Option.bind_some]
  rw [run_append,t.h43]
  simp only [Option.bind_some]
  rw [run_append,t.h44]
  simp only [Option.bind_some]
  rw [run_append,t.h45]
  simp only [Option.bind_some]
  rw [run_append,t.h46]
  simp only [Option.bind_some]
  rw [run_append,t.h47]
  simp only [Option.bind_some]
  rw [run_append,t.h48]
  simp only [Option.bind_some]
  rw [run_append,t.h49]
  simp only [Option.bind_some]
  rw [run_append,t.h50]
  simp only [Option.bind_some]
  rw [run_append,t.h51]
  simp only [Option.bind_some]
  rw [run_append,t.h52]
  simp only [Option.bind_some]
  rw [run_append,t.h53]
  simp only [Option.bind_some]
  rw [run_append,t.h54]
  simp only [Option.bind_some]
  rw [run_append,t.h55]
  simp only [Option.bind_some]
  rw [run_append,t.h56]
  simp only [Option.bind_some]
  rw [run_append,t.h57]
  simp only [Option.bind_some]
  rw [run_append,t.h58]
  simp only [Option.bind_some]
  rw [run_append,t.h59]
  simp only [Option.bind_some]
  rw [run_append,t.h60]
  simp only [Option.bind_some]
  rw [run_append,t.h61]
  simp only [Option.bind_some]
  rw [run_append,t.h62]
  simp only [Option.bind_some]
  rw [run_append,t.h63]
  simp only [Option.bind_some]
  rw [run_append,t.h64]
  simp only [Option.bind_some]
  rw [run_append,t.h65]
  simp only [Option.bind_some]
  exact t.h66
#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  s6 : State α
  s7 : State α
  s8 : State α
  s9 : State α
  s10 : State α
  s11 : State α
  s12 : State α
  s13 : State α
  s14 : State α
  s15 : State α
  s16 : State α
  s17 : State α
  s18 : State α
  s19 : State α
  s20 : State α
  s21 : State α
  s22 : State α
  s23 : State α
  s24 : State α
  s25 : State α
  s26 : State α
  s27 : State α
  s28 : State α
  s29 : State α
  s30 : State α
  s31 : State α
  s32 : State α
  s33 : State α
  s34 : State α
  s35 : State α
  s36 : State α
  s37 : State α
  s38 : State α
  s39 : State α
  s40 : State α
  s41 : State α
  s42 : State α
  s43 : State α
  s44 : State α
  s45 : State α
  s46 : State α
  s47 : State α
  s48 : State α
  s49 : State α
  s50 : State α
  s51 : State α
  s52 : State α
  s53 : State α
  s54 : State α
  s55 : State α
  s56 : State α
  s57 : State α
  s58 : State α
  s59 : State α
  s60 : State α
  s61 : State α
  s62 : State α
  s63 : State α
  s64 : State α
  s65 : State α
  s66 : State α
  s67 : State α
  h0 : run (model M) candidate0.surfaceBody initial=some s0
  h1 : run (model M) candidate1.surfaceBody s0=some s1
  h2 : run (model M) candidate2.surfaceBody s1=some s2
  h3 : run (model M) candidate3.surfaceBody s2=some s3
  h4 : run (model M) candidate4.surfaceBody s3=some s4
  h5 : run (model M) candidate5.surfaceBody s4=some s5
  h6 : run (model M) candidate6.surfaceBody s5=some s6
  h7 : run (model M) candidate7.surfaceBody s6=some s7
  h8 : run (model M) candidate8.surfaceBody s7=some s8
  h9 : run (model M) candidate9.surfaceBody s8=some s9
  h10 : run (model M) candidate10.surfaceBody s9=some s10
  h11 : run (model M) candidate11.surfaceBody s10=some s11
  h12 : run (model M) candidate12.surfaceBody s11=some s12
  h13 : run (model M) candidate13.surfaceBody s12=some s13
  h14 : run (model M) candidate14.surfaceBody s13=some s14
  h15 : run (model M) candidate15.surfaceBody s14=some s15
  h16 : run (model M) candidate16.surfaceBody s15=some s16
  h17 : run (model M) candidate17.surfaceBody s16=some s17
  h18 : run (model M) candidate18.surfaceBody s17=some s18
  h19 : run (model M) candidate19.surfaceBody s18=some s19
  h20 : run (model M) candidate20.surfaceBody s19=some s20
  h21 : run (model M) candidate21.surfaceBody s20=some s21
  h22 : run (model M) candidate22.surfaceBody s21=some s22
  h23 : run (model M) candidate23.surfaceBody s22=some s23
  h24 : run (model M) candidate24.surfaceBody s23=some s24
  h25 : run (model M) candidate25.surfaceBody s24=some s25
  h26 : run (model M) candidate26.surfaceBody s25=some s26
  h27 : run (model M) candidate27.surfaceBody s26=some s27
  h28 : run (model M) candidate28.surfaceBody s27=some s28
  h29 : run (model M) candidate29.surfaceBody s28=some s29
  h30 : run (model M) candidate30.surfaceBody s29=some s30
  h31 : run (model M) candidate31.surfaceBody s30=some s31
  h32 : run (model M) candidate32.surfaceBody s31=some s32
  h33 : run (model M) candidate33.surfaceBody s32=some s33
  h34 : run (model M) candidate34.surfaceBody s33=some s34
  h35 : run (model M) candidate35.surfaceBody s34=some s35
  h36 : run (model M) candidate36.surfaceBody s35=some s36
  h37 : run (model M) candidate37.surfaceBody s36=some s37
  h38 : run (model M) candidate38.surfaceBody s37=some s38
  h39 : run (model M) candidate39.surfaceBody s38=some s39
  h40 : run (model M) candidate40.surfaceBody s39=some s40
  h41 : run (model M) candidate41.surfaceBody s40=some s41
  h42 : run (model M) candidate42.surfaceBody s41=some s42
  h43 : run (model M) candidate43.surfaceBody s42=some s43
  h44 : run (model M) candidate44.surfaceBody s43=some s44
  h45 : run (model M) candidate45.surfaceBody s44=some s45
  h46 : run (model M) candidate46.surfaceBody s45=some s46
  h47 : run (model M) candidate47.surfaceBody s46=some s47
  h48 : run (model M) candidate48.surfaceBody s47=some s48
  h49 : run (model M) candidate49.surfaceBody s48=some s49
  h50 : run (model M) candidate50.surfaceBody s49=some s50
  h51 : run (model M) candidate51.surfaceBody s50=some s51
  h52 : run (model M) candidate52.surfaceBody s51=some s52
  h53 : run (model M) candidate53.surfaceBody s52=some s53
  h54 : run (model M) candidate54.surfaceBody s53=some s54
  h55 : run (model M) candidate55.surfaceBody s54=some s55
  h56 : run (model M) candidate56.surfaceBody s55=some s56
  h57 : run (model M) candidate57.surfaceBody s56=some s57
  h58 : run (model M) candidate58.surfaceBody s57=some s58
  h59 : run (model M) candidate59.surfaceBody s58=some s59
  h60 : run (model M) candidate60.surfaceBody s59=some s60
  h61 : run (model M) candidate61.surfaceBody s60=some s61
  h62 : run (model M) candidate62.surfaceBody s61=some s62
  h63 : run (model M) candidate63.surfaceBody s62=some s63
  h64 : run (model M) candidate64.surfaceBody s63=some s64
  h65 : run (model M) candidate65.surfaceBody s64=some s65
  h66 : run (model M) candidate66.surfaceBody s65=some s66
  h67 : run (model M) candidate67.surfaceBody s66=some s67

def candidateTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) : CandidateTrace M initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution M initial
  obtain ⟨s1,h1⟩ := candidate1Execution M s0
  obtain ⟨s2,h2⟩ := candidate2Execution M s1
  obtain ⟨s3,h3⟩ := candidate3Execution M s2
  obtain ⟨s4,h4⟩ := candidate4Execution M s3
  obtain ⟨s5,h5⟩ := candidate5Execution M s4
  obtain ⟨s6,h6⟩ := candidate6Execution M s5
  obtain ⟨s7,h7⟩ := candidate7Execution M s6
  obtain ⟨s8,h8⟩ := candidate8Execution M s7
  obtain ⟨s9,h9⟩ := candidate9Execution M s8
  obtain ⟨s10,h10⟩ := candidate10Execution M s9
  obtain ⟨s11,h11⟩ := candidate11Execution M s10
  obtain ⟨s12,h12⟩ := candidate12Execution M s11
  obtain ⟨s13,h13⟩ := candidate13Execution M s12
  obtain ⟨s14,h14⟩ := candidate14Execution M s13
  obtain ⟨s15,h15⟩ := candidate15Execution M s14
  obtain ⟨s16,h16⟩ := candidate16Execution M s15
  obtain ⟨s17,h17⟩ := candidate17Execution M s16
  obtain ⟨s18,h18⟩ := candidate18Execution M s17
  obtain ⟨s19,h19⟩ := candidate19Execution M s18
  obtain ⟨s20,h20⟩ := candidate20Execution M s19
  obtain ⟨s21,h21⟩ := candidate21Execution M s20
  obtain ⟨s22,h22⟩ := candidate22Execution M s21
  obtain ⟨s23,h23⟩ := candidate23Execution M s22
  obtain ⟨s24,h24⟩ := candidate24Execution M s23
  obtain ⟨s25,h25⟩ := candidate25Execution M s24
  obtain ⟨s26,h26⟩ := candidate26Execution M s25
  obtain ⟨s27,h27⟩ := candidate27Execution M s26
  obtain ⟨s28,h28⟩ := candidate28Execution M s27
  obtain ⟨s29,h29⟩ := candidate29Execution M s28
  obtain ⟨s30,h30⟩ := candidate30Execution M s29
  obtain ⟨s31,h31⟩ := candidate31Execution M s30
  obtain ⟨s32,h32⟩ := candidate32Execution M s31
  obtain ⟨s33,h33⟩ := candidate33Execution M s32
  obtain ⟨s34,h34⟩ := candidate34Execution M s33
  obtain ⟨s35,h35⟩ := candidate35Execution M s34
  obtain ⟨s36,h36⟩ := candidate36Execution M s35
  obtain ⟨s37,h37⟩ := candidate37Execution M s36
  obtain ⟨s38,h38⟩ := candidate38Execution M s37
  obtain ⟨s39,h39⟩ := candidate39Execution M s38
  obtain ⟨s40,h40⟩ := candidate40Execution M s39
  obtain ⟨s41,h41⟩ := candidate41Execution M s40
  obtain ⟨s42,h42⟩ := candidate42Execution M s41
  obtain ⟨s43,h43⟩ := candidate43Execution M s42
  obtain ⟨s44,h44⟩ := candidate44Execution M s43
  obtain ⟨s45,h45⟩ := candidate45Execution M s44
  obtain ⟨s46,h46⟩ := candidate46Execution M s45
  obtain ⟨s47,h47⟩ := candidate47Execution M s46
  obtain ⟨s48,h48⟩ := candidate48Execution M s47
  obtain ⟨s49,h49⟩ := candidate49Execution M s48
  obtain ⟨s50,h50⟩ := candidate50Execution M s49
  obtain ⟨s51,h51⟩ := candidate51Execution M s50
  obtain ⟨s52,h52⟩ := candidate52Execution M s51
  obtain ⟨s53,h53⟩ := candidate53Execution M s52
  obtain ⟨s54,h54⟩ := candidate54Execution M s53
  obtain ⟨s55,h55⟩ := candidate55Execution M s54
  obtain ⟨s56,h56⟩ := candidate56Execution M s55
  obtain ⟨s57,h57⟩ := candidate57Execution M s56
  obtain ⟨s58,h58⟩ := candidate58Execution M s57
  obtain ⟨s59,h59⟩ := candidate59Execution M s58
  obtain ⟨s60,h60⟩ := candidate60Execution M s59
  obtain ⟨s61,h61⟩ := candidate61Execution M s60
  obtain ⟨s62,h62⟩ := candidate62Execution M s61
  obtain ⟨s63,h63⟩ := candidate63Execution M s62
  obtain ⟨s64,h64⟩ := candidate64Execution M s63
  obtain ⟨s65,h65⟩ := candidate65Execution M s64
  obtain ⟨s66,h66⟩ := candidate66Execution M s65
  obtain ⟨s67,h67⟩ := candidate67Execution M s66
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67⟩

theorem candidate_trace_run {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) (t : CandidateTrace M initial) :
    run (model M) candidateSource.surfaceBody initial=some t.s67 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  rw [run_append,t.h7]
  simp only [Option.bind_some]
  rw [run_append,t.h8]
  simp only [Option.bind_some]
  rw [run_append,t.h9]
  simp only [Option.bind_some]
  rw [run_append,t.h10]
  simp only [Option.bind_some]
  rw [run_append,t.h11]
  simp only [Option.bind_some]
  rw [run_append,t.h12]
  simp only [Option.bind_some]
  rw [run_append,t.h13]
  simp only [Option.bind_some]
  rw [run_append,t.h14]
  simp only [Option.bind_some]
  rw [run_append,t.h15]
  simp only [Option.bind_some]
  rw [run_append,t.h16]
  simp only [Option.bind_some]
  rw [run_append,t.h17]
  simp only [Option.bind_some]
  rw [run_append,t.h18]
  simp only [Option.bind_some]
  rw [run_append,t.h19]
  simp only [Option.bind_some]
  rw [run_append,t.h20]
  simp only [Option.bind_some]
  rw [run_append,t.h21]
  simp only [Option.bind_some]
  rw [run_append,t.h22]
  simp only [Option.bind_some]
  rw [run_append,t.h23]
  simp only [Option.bind_some]
  rw [run_append,t.h24]
  simp only [Option.bind_some]
  rw [run_append,t.h25]
  simp only [Option.bind_some]
  rw [run_append,t.h26]
  simp only [Option.bind_some]
  rw [run_append,t.h27]
  simp only [Option.bind_some]
  rw [run_append,t.h28]
  simp only [Option.bind_some]
  rw [run_append,t.h29]
  simp only [Option.bind_some]
  rw [run_append,t.h30]
  simp only [Option.bind_some]
  rw [run_append,t.h31]
  simp only [Option.bind_some]
  rw [run_append,t.h32]
  simp only [Option.bind_some]
  rw [run_append,t.h33]
  simp only [Option.bind_some]
  rw [run_append,t.h34]
  simp only [Option.bind_some]
  rw [run_append,t.h35]
  simp only [Option.bind_some]
  rw [run_append,t.h36]
  simp only [Option.bind_some]
  rw [run_append,t.h37]
  simp only [Option.bind_some]
  rw [run_append,t.h38]
  simp only [Option.bind_some]
  rw [run_append,t.h39]
  simp only [Option.bind_some]
  rw [run_append,t.h40]
  simp only [Option.bind_some]
  rw [run_append,t.h41]
  simp only [Option.bind_some]
  rw [run_append,t.h42]
  simp only [Option.bind_some]
  rw [run_append,t.h43]
  simp only [Option.bind_some]
  rw [run_append,t.h44]
  simp only [Option.bind_some]
  rw [run_append,t.h45]
  simp only [Option.bind_some]
  rw [run_append,t.h46]
  simp only [Option.bind_some]
  rw [run_append,t.h47]
  simp only [Option.bind_some]
  rw [run_append,t.h48]
  simp only [Option.bind_some]
  rw [run_append,t.h49]
  simp only [Option.bind_some]
  rw [run_append,t.h50]
  simp only [Option.bind_some]
  rw [run_append,t.h51]
  simp only [Option.bind_some]
  rw [run_append,t.h52]
  simp only [Option.bind_some]
  rw [run_append,t.h53]
  simp only [Option.bind_some]
  rw [run_append,t.h54]
  simp only [Option.bind_some]
  rw [run_append,t.h55]
  simp only [Option.bind_some]
  rw [run_append,t.h56]
  simp only [Option.bind_some]
  rw [run_append,t.h57]
  simp only [Option.bind_some]
  rw [run_append,t.h58]
  simp only [Option.bind_some]
  rw [run_append,t.h59]
  simp only [Option.bind_some]
  rw [run_append,t.h60]
  simp only [Option.bind_some]
  rw [run_append,t.h61]
  simp only [Option.bind_some]
  rw [run_append,t.h62]
  simp only [Option.bind_some]
  rw [run_append,t.h63]
  simp only [Option.bind_some]
  rw [run_append,t.h64]
  simp only [Option.bind_some]
  rw [run_append,t.h65]
  simp only [Option.bind_some]
  rw [run_append,t.h66]
  simp only [Option.bind_some]
  exact t.h67
#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

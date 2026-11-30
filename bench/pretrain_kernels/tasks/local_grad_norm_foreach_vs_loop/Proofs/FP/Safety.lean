import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyOriginal00
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyOriginal16
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyOriginal32
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyOriginal48
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyOriginal64
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyCandidate00
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyCandidate16
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyCandidate32
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyCandidate48
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SafetyCandidate64

namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) (t : OriginalTrace M initial) :
    Safety.traceSafeList (model M) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe M bounds wide initial,?_⟩
  intro z0 hz0
  have same0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M bounds wide t.s0,?_⟩
  intro z1 hz1
  have same1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe M bounds wide t.s1,?_⟩
  intro z2 hz2
  have same2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe M bounds wide t.s2,?_⟩
  intro z3 hz3
  have same3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe M bounds wide t.s3,?_⟩
  intro z4 hz4
  have same4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨original5_safe M bounds wide t.s4,?_⟩
  intro z5 hz5
  have same5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  rw [Safety.traceSafeList_append]
  refine ⟨original6_safe M bounds wide t.s5,?_⟩
  intro z6 hz6
  have same6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  rw [Safety.traceSafeList_append]
  refine ⟨original7_safe M bounds wide t.s6,?_⟩
  intro z7 hz7
  have same7 : z7=t.s7 := Option.some.inj (hz7.symm.trans t.h7)
  subst z7
  rw [Safety.traceSafeList_append]
  refine ⟨original8_safe M bounds wide t.s7,?_⟩
  intro z8 hz8
  have same8 : z8=t.s8 := Option.some.inj (hz8.symm.trans t.h8)
  subst z8
  rw [Safety.traceSafeList_append]
  refine ⟨original9_safe M bounds wide t.s8,?_⟩
  intro z9 hz9
  have same9 : z9=t.s9 := Option.some.inj (hz9.symm.trans t.h9)
  subst z9
  rw [Safety.traceSafeList_append]
  refine ⟨original10_safe M bounds wide t.s9,?_⟩
  intro z10 hz10
  have same10 : z10=t.s10 := Option.some.inj (hz10.symm.trans t.h10)
  subst z10
  rw [Safety.traceSafeList_append]
  refine ⟨original11_safe M bounds wide t.s10,?_⟩
  intro z11 hz11
  have same11 : z11=t.s11 := Option.some.inj (hz11.symm.trans t.h11)
  subst z11
  rw [Safety.traceSafeList_append]
  refine ⟨original12_safe M bounds wide t.s11,?_⟩
  intro z12 hz12
  have same12 : z12=t.s12 := Option.some.inj (hz12.symm.trans t.h12)
  subst z12
  rw [Safety.traceSafeList_append]
  refine ⟨original13_safe M bounds wide t.s12,?_⟩
  intro z13 hz13
  have same13 : z13=t.s13 := Option.some.inj (hz13.symm.trans t.h13)
  subst z13
  rw [Safety.traceSafeList_append]
  refine ⟨original14_safe M bounds wide t.s13,?_⟩
  intro z14 hz14
  have same14 : z14=t.s14 := Option.some.inj (hz14.symm.trans t.h14)
  subst z14
  rw [Safety.traceSafeList_append]
  refine ⟨original15_safe M bounds wide t.s14,?_⟩
  intro z15 hz15
  have same15 : z15=t.s15 := Option.some.inj (hz15.symm.trans t.h15)
  subst z15
  rw [Safety.traceSafeList_append]
  refine ⟨original16_safe M bounds wide t.s15,?_⟩
  intro z16 hz16
  have same16 : z16=t.s16 := Option.some.inj (hz16.symm.trans t.h16)
  subst z16
  rw [Safety.traceSafeList_append]
  refine ⟨original17_safe M bounds wide t.s16,?_⟩
  intro z17 hz17
  have same17 : z17=t.s17 := Option.some.inj (hz17.symm.trans t.h17)
  subst z17
  rw [Safety.traceSafeList_append]
  refine ⟨original18_safe M bounds wide t.s17,?_⟩
  intro z18 hz18
  have same18 : z18=t.s18 := Option.some.inj (hz18.symm.trans t.h18)
  subst z18
  rw [Safety.traceSafeList_append]
  refine ⟨original19_safe M bounds wide t.s18,?_⟩
  intro z19 hz19
  have same19 : z19=t.s19 := Option.some.inj (hz19.symm.trans t.h19)
  subst z19
  rw [Safety.traceSafeList_append]
  refine ⟨original20_safe M bounds wide t.s19,?_⟩
  intro z20 hz20
  have same20 : z20=t.s20 := Option.some.inj (hz20.symm.trans t.h20)
  subst z20
  rw [Safety.traceSafeList_append]
  refine ⟨original21_safe M bounds wide t.s20,?_⟩
  intro z21 hz21
  have same21 : z21=t.s21 := Option.some.inj (hz21.symm.trans t.h21)
  subst z21
  rw [Safety.traceSafeList_append]
  refine ⟨original22_safe M bounds wide t.s21,?_⟩
  intro z22 hz22
  have same22 : z22=t.s22 := Option.some.inj (hz22.symm.trans t.h22)
  subst z22
  rw [Safety.traceSafeList_append]
  refine ⟨original23_safe M bounds wide t.s22,?_⟩
  intro z23 hz23
  have same23 : z23=t.s23 := Option.some.inj (hz23.symm.trans t.h23)
  subst z23
  rw [Safety.traceSafeList_append]
  refine ⟨original24_safe M bounds wide t.s23,?_⟩
  intro z24 hz24
  have same24 : z24=t.s24 := Option.some.inj (hz24.symm.trans t.h24)
  subst z24
  rw [Safety.traceSafeList_append]
  refine ⟨original25_safe M bounds wide t.s24,?_⟩
  intro z25 hz25
  have same25 : z25=t.s25 := Option.some.inj (hz25.symm.trans t.h25)
  subst z25
  rw [Safety.traceSafeList_append]
  refine ⟨original26_safe M bounds wide t.s25,?_⟩
  intro z26 hz26
  have same26 : z26=t.s26 := Option.some.inj (hz26.symm.trans t.h26)
  subst z26
  rw [Safety.traceSafeList_append]
  refine ⟨original27_safe M bounds wide t.s26,?_⟩
  intro z27 hz27
  have same27 : z27=t.s27 := Option.some.inj (hz27.symm.trans t.h27)
  subst z27
  rw [Safety.traceSafeList_append]
  refine ⟨original28_safe M bounds wide t.s27,?_⟩
  intro z28 hz28
  have same28 : z28=t.s28 := Option.some.inj (hz28.symm.trans t.h28)
  subst z28
  rw [Safety.traceSafeList_append]
  refine ⟨original29_safe M bounds wide t.s28,?_⟩
  intro z29 hz29
  have same29 : z29=t.s29 := Option.some.inj (hz29.symm.trans t.h29)
  subst z29
  rw [Safety.traceSafeList_append]
  refine ⟨original30_safe M bounds wide t.s29,?_⟩
  intro z30 hz30
  have same30 : z30=t.s30 := Option.some.inj (hz30.symm.trans t.h30)
  subst z30
  rw [Safety.traceSafeList_append]
  refine ⟨original31_safe M bounds wide t.s30,?_⟩
  intro z31 hz31
  have same31 : z31=t.s31 := Option.some.inj (hz31.symm.trans t.h31)
  subst z31
  rw [Safety.traceSafeList_append]
  refine ⟨original32_safe M bounds wide t.s31,?_⟩
  intro z32 hz32
  have same32 : z32=t.s32 := Option.some.inj (hz32.symm.trans t.h32)
  subst z32
  rw [Safety.traceSafeList_append]
  refine ⟨original33_safe M bounds wide t.s32,?_⟩
  intro z33 hz33
  have same33 : z33=t.s33 := Option.some.inj (hz33.symm.trans t.h33)
  subst z33
  rw [Safety.traceSafeList_append]
  refine ⟨original34_safe M bounds wide t.s33,?_⟩
  intro z34 hz34
  have same34 : z34=t.s34 := Option.some.inj (hz34.symm.trans t.h34)
  subst z34
  rw [Safety.traceSafeList_append]
  refine ⟨original35_safe M bounds wide t.s34,?_⟩
  intro z35 hz35
  have same35 : z35=t.s35 := Option.some.inj (hz35.symm.trans t.h35)
  subst z35
  rw [Safety.traceSafeList_append]
  refine ⟨original36_safe M bounds wide t.s35,?_⟩
  intro z36 hz36
  have same36 : z36=t.s36 := Option.some.inj (hz36.symm.trans t.h36)
  subst z36
  rw [Safety.traceSafeList_append]
  refine ⟨original37_safe M bounds wide t.s36,?_⟩
  intro z37 hz37
  have same37 : z37=t.s37 := Option.some.inj (hz37.symm.trans t.h37)
  subst z37
  rw [Safety.traceSafeList_append]
  refine ⟨original38_safe M bounds wide t.s37,?_⟩
  intro z38 hz38
  have same38 : z38=t.s38 := Option.some.inj (hz38.symm.trans t.h38)
  subst z38
  rw [Safety.traceSafeList_append]
  refine ⟨original39_safe M bounds wide t.s38,?_⟩
  intro z39 hz39
  have same39 : z39=t.s39 := Option.some.inj (hz39.symm.trans t.h39)
  subst z39
  rw [Safety.traceSafeList_append]
  refine ⟨original40_safe M bounds wide t.s39,?_⟩
  intro z40 hz40
  have same40 : z40=t.s40 := Option.some.inj (hz40.symm.trans t.h40)
  subst z40
  rw [Safety.traceSafeList_append]
  refine ⟨original41_safe M bounds wide t.s40,?_⟩
  intro z41 hz41
  have same41 : z41=t.s41 := Option.some.inj (hz41.symm.trans t.h41)
  subst z41
  rw [Safety.traceSafeList_append]
  refine ⟨original42_safe M bounds wide t.s41,?_⟩
  intro z42 hz42
  have same42 : z42=t.s42 := Option.some.inj (hz42.symm.trans t.h42)
  subst z42
  rw [Safety.traceSafeList_append]
  refine ⟨original43_safe M bounds wide t.s42,?_⟩
  intro z43 hz43
  have same43 : z43=t.s43 := Option.some.inj (hz43.symm.trans t.h43)
  subst z43
  rw [Safety.traceSafeList_append]
  refine ⟨original44_safe M bounds wide t.s43,?_⟩
  intro z44 hz44
  have same44 : z44=t.s44 := Option.some.inj (hz44.symm.trans t.h44)
  subst z44
  rw [Safety.traceSafeList_append]
  refine ⟨original45_safe M bounds wide t.s44,?_⟩
  intro z45 hz45
  have same45 : z45=t.s45 := Option.some.inj (hz45.symm.trans t.h45)
  subst z45
  rw [Safety.traceSafeList_append]
  refine ⟨original46_safe M bounds wide t.s45,?_⟩
  intro z46 hz46
  have same46 : z46=t.s46 := Option.some.inj (hz46.symm.trans t.h46)
  subst z46
  rw [Safety.traceSafeList_append]
  refine ⟨original47_safe M bounds wide t.s46,?_⟩
  intro z47 hz47
  have same47 : z47=t.s47 := Option.some.inj (hz47.symm.trans t.h47)
  subst z47
  rw [Safety.traceSafeList_append]
  refine ⟨original48_safe M bounds wide t.s47,?_⟩
  intro z48 hz48
  have same48 : z48=t.s48 := Option.some.inj (hz48.symm.trans t.h48)
  subst z48
  rw [Safety.traceSafeList_append]
  refine ⟨original49_safe M bounds wide t.s48,?_⟩
  intro z49 hz49
  have same49 : z49=t.s49 := Option.some.inj (hz49.symm.trans t.h49)
  subst z49
  rw [Safety.traceSafeList_append]
  refine ⟨original50_safe M bounds wide t.s49,?_⟩
  intro z50 hz50
  have same50 : z50=t.s50 := Option.some.inj (hz50.symm.trans t.h50)
  subst z50
  rw [Safety.traceSafeList_append]
  refine ⟨original51_safe M bounds wide t.s50,?_⟩
  intro z51 hz51
  have same51 : z51=t.s51 := Option.some.inj (hz51.symm.trans t.h51)
  subst z51
  rw [Safety.traceSafeList_append]
  refine ⟨original52_safe M bounds wide t.s51,?_⟩
  intro z52 hz52
  have same52 : z52=t.s52 := Option.some.inj (hz52.symm.trans t.h52)
  subst z52
  rw [Safety.traceSafeList_append]
  refine ⟨original53_safe M bounds wide t.s52,?_⟩
  intro z53 hz53
  have same53 : z53=t.s53 := Option.some.inj (hz53.symm.trans t.h53)
  subst z53
  rw [Safety.traceSafeList_append]
  refine ⟨original54_safe M bounds wide t.s53,?_⟩
  intro z54 hz54
  have same54 : z54=t.s54 := Option.some.inj (hz54.symm.trans t.h54)
  subst z54
  rw [Safety.traceSafeList_append]
  refine ⟨original55_safe M bounds wide t.s54,?_⟩
  intro z55 hz55
  have same55 : z55=t.s55 := Option.some.inj (hz55.symm.trans t.h55)
  subst z55
  rw [Safety.traceSafeList_append]
  refine ⟨original56_safe M bounds wide t.s55,?_⟩
  intro z56 hz56
  have same56 : z56=t.s56 := Option.some.inj (hz56.symm.trans t.h56)
  subst z56
  rw [Safety.traceSafeList_append]
  refine ⟨original57_safe M bounds wide t.s56,?_⟩
  intro z57 hz57
  have same57 : z57=t.s57 := Option.some.inj (hz57.symm.trans t.h57)
  subst z57
  rw [Safety.traceSafeList_append]
  refine ⟨original58_safe M bounds wide t.s57,?_⟩
  intro z58 hz58
  have same58 : z58=t.s58 := Option.some.inj (hz58.symm.trans t.h58)
  subst z58
  rw [Safety.traceSafeList_append]
  refine ⟨original59_safe M bounds wide t.s58,?_⟩
  intro z59 hz59
  have same59 : z59=t.s59 := Option.some.inj (hz59.symm.trans t.h59)
  subst z59
  rw [Safety.traceSafeList_append]
  refine ⟨original60_safe M bounds wide t.s59,?_⟩
  intro z60 hz60
  have same60 : z60=t.s60 := Option.some.inj (hz60.symm.trans t.h60)
  subst z60
  rw [Safety.traceSafeList_append]
  refine ⟨original61_safe M bounds wide t.s60,?_⟩
  intro z61 hz61
  have same61 : z61=t.s61 := Option.some.inj (hz61.symm.trans t.h61)
  subst z61
  rw [Safety.traceSafeList_append]
  refine ⟨original62_safe M bounds wide t.s61,?_⟩
  intro z62 hz62
  have same62 : z62=t.s62 := Option.some.inj (hz62.symm.trans t.h62)
  subst z62
  rw [Safety.traceSafeList_append]
  refine ⟨original63_safe M bounds wide t.s62,?_⟩
  intro z63 hz63
  have same63 : z63=t.s63 := Option.some.inj (hz63.symm.trans t.h63)
  subst z63
  rw [Safety.traceSafeList_append]
  refine ⟨original64_safe M bounds wide t.s63,?_⟩
  intro z64 hz64
  have same64 : z64=t.s64 := Option.some.inj (hz64.symm.trans t.h64)
  subst z64
  rw [Safety.traceSafeList_append]
  refine ⟨original65_safe M bounds wide t.s64,?_⟩
  intro z65 hz65
  have same65 : z65=t.s65 := Option.some.inj (hz65.symm.trans t.h65)
  subst z65
  exact original66_safe M bounds wide t.s65
#axiomsClean original_trace_safe

theorem candidate_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) (t : CandidateTrace M initial) :
    Safety.traceSafeList (model M) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe M bounds wide initial,?_⟩
  intro z0 hz0
  have same0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe M bounds wide t.s0,?_⟩
  intro z1 hz1
  have same1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe M bounds wide t.s1,?_⟩
  intro z2 hz2
  have same2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe M bounds wide t.s2,?_⟩
  intro z3 hz3
  have same3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨candidate4_safe M bounds wide t.s3,?_⟩
  intro z4 hz4
  have same4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨candidate5_safe M bounds wide t.s4,?_⟩
  intro z5 hz5
  have same5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  rw [Safety.traceSafeList_append]
  refine ⟨candidate6_safe M bounds wide t.s5,?_⟩
  intro z6 hz6
  have same6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  rw [Safety.traceSafeList_append]
  refine ⟨candidate7_safe M bounds wide t.s6,?_⟩
  intro z7 hz7
  have same7 : z7=t.s7 := Option.some.inj (hz7.symm.trans t.h7)
  subst z7
  rw [Safety.traceSafeList_append]
  refine ⟨candidate8_safe M bounds wide t.s7,?_⟩
  intro z8 hz8
  have same8 : z8=t.s8 := Option.some.inj (hz8.symm.trans t.h8)
  subst z8
  rw [Safety.traceSafeList_append]
  refine ⟨candidate9_safe M bounds wide t.s8,?_⟩
  intro z9 hz9
  have same9 : z9=t.s9 := Option.some.inj (hz9.symm.trans t.h9)
  subst z9
  rw [Safety.traceSafeList_append]
  refine ⟨candidate10_safe M bounds wide t.s9,?_⟩
  intro z10 hz10
  have same10 : z10=t.s10 := Option.some.inj (hz10.symm.trans t.h10)
  subst z10
  rw [Safety.traceSafeList_append]
  refine ⟨candidate11_safe M bounds wide t.s10,?_⟩
  intro z11 hz11
  have same11 : z11=t.s11 := Option.some.inj (hz11.symm.trans t.h11)
  subst z11
  rw [Safety.traceSafeList_append]
  refine ⟨candidate12_safe M bounds wide t.s11,?_⟩
  intro z12 hz12
  have same12 : z12=t.s12 := Option.some.inj (hz12.symm.trans t.h12)
  subst z12
  rw [Safety.traceSafeList_append]
  refine ⟨candidate13_safe M bounds wide t.s12,?_⟩
  intro z13 hz13
  have same13 : z13=t.s13 := Option.some.inj (hz13.symm.trans t.h13)
  subst z13
  rw [Safety.traceSafeList_append]
  refine ⟨candidate14_safe M bounds wide t.s13,?_⟩
  intro z14 hz14
  have same14 : z14=t.s14 := Option.some.inj (hz14.symm.trans t.h14)
  subst z14
  rw [Safety.traceSafeList_append]
  refine ⟨candidate15_safe M bounds wide t.s14,?_⟩
  intro z15 hz15
  have same15 : z15=t.s15 := Option.some.inj (hz15.symm.trans t.h15)
  subst z15
  rw [Safety.traceSafeList_append]
  refine ⟨candidate16_safe M bounds wide t.s15,?_⟩
  intro z16 hz16
  have same16 : z16=t.s16 := Option.some.inj (hz16.symm.trans t.h16)
  subst z16
  rw [Safety.traceSafeList_append]
  refine ⟨candidate17_safe M bounds wide t.s16,?_⟩
  intro z17 hz17
  have same17 : z17=t.s17 := Option.some.inj (hz17.symm.trans t.h17)
  subst z17
  rw [Safety.traceSafeList_append]
  refine ⟨candidate18_safe M bounds wide t.s17,?_⟩
  intro z18 hz18
  have same18 : z18=t.s18 := Option.some.inj (hz18.symm.trans t.h18)
  subst z18
  rw [Safety.traceSafeList_append]
  refine ⟨candidate19_safe M bounds wide t.s18,?_⟩
  intro z19 hz19
  have same19 : z19=t.s19 := Option.some.inj (hz19.symm.trans t.h19)
  subst z19
  rw [Safety.traceSafeList_append]
  refine ⟨candidate20_safe M bounds wide t.s19,?_⟩
  intro z20 hz20
  have same20 : z20=t.s20 := Option.some.inj (hz20.symm.trans t.h20)
  subst z20
  rw [Safety.traceSafeList_append]
  refine ⟨candidate21_safe M bounds wide t.s20,?_⟩
  intro z21 hz21
  have same21 : z21=t.s21 := Option.some.inj (hz21.symm.trans t.h21)
  subst z21
  rw [Safety.traceSafeList_append]
  refine ⟨candidate22_safe M bounds wide t.s21,?_⟩
  intro z22 hz22
  have same22 : z22=t.s22 := Option.some.inj (hz22.symm.trans t.h22)
  subst z22
  rw [Safety.traceSafeList_append]
  refine ⟨candidate23_safe M bounds wide t.s22,?_⟩
  intro z23 hz23
  have same23 : z23=t.s23 := Option.some.inj (hz23.symm.trans t.h23)
  subst z23
  rw [Safety.traceSafeList_append]
  refine ⟨candidate24_safe M bounds wide t.s23,?_⟩
  intro z24 hz24
  have same24 : z24=t.s24 := Option.some.inj (hz24.symm.trans t.h24)
  subst z24
  rw [Safety.traceSafeList_append]
  refine ⟨candidate25_safe M bounds wide t.s24,?_⟩
  intro z25 hz25
  have same25 : z25=t.s25 := Option.some.inj (hz25.symm.trans t.h25)
  subst z25
  rw [Safety.traceSafeList_append]
  refine ⟨candidate26_safe M bounds wide t.s25,?_⟩
  intro z26 hz26
  have same26 : z26=t.s26 := Option.some.inj (hz26.symm.trans t.h26)
  subst z26
  rw [Safety.traceSafeList_append]
  refine ⟨candidate27_safe M bounds wide t.s26,?_⟩
  intro z27 hz27
  have same27 : z27=t.s27 := Option.some.inj (hz27.symm.trans t.h27)
  subst z27
  rw [Safety.traceSafeList_append]
  refine ⟨candidate28_safe M bounds wide t.s27,?_⟩
  intro z28 hz28
  have same28 : z28=t.s28 := Option.some.inj (hz28.symm.trans t.h28)
  subst z28
  rw [Safety.traceSafeList_append]
  refine ⟨candidate29_safe M bounds wide t.s28,?_⟩
  intro z29 hz29
  have same29 : z29=t.s29 := Option.some.inj (hz29.symm.trans t.h29)
  subst z29
  rw [Safety.traceSafeList_append]
  refine ⟨candidate30_safe M bounds wide t.s29,?_⟩
  intro z30 hz30
  have same30 : z30=t.s30 := Option.some.inj (hz30.symm.trans t.h30)
  subst z30
  rw [Safety.traceSafeList_append]
  refine ⟨candidate31_safe M bounds wide t.s30,?_⟩
  intro z31 hz31
  have same31 : z31=t.s31 := Option.some.inj (hz31.symm.trans t.h31)
  subst z31
  rw [Safety.traceSafeList_append]
  refine ⟨candidate32_safe M bounds wide t.s31,?_⟩
  intro z32 hz32
  have same32 : z32=t.s32 := Option.some.inj (hz32.symm.trans t.h32)
  subst z32
  rw [Safety.traceSafeList_append]
  refine ⟨candidate33_safe M bounds wide t.s32,?_⟩
  intro z33 hz33
  have same33 : z33=t.s33 := Option.some.inj (hz33.symm.trans t.h33)
  subst z33
  rw [Safety.traceSafeList_append]
  refine ⟨candidate34_safe M bounds wide t.s33,?_⟩
  intro z34 hz34
  have same34 : z34=t.s34 := Option.some.inj (hz34.symm.trans t.h34)
  subst z34
  rw [Safety.traceSafeList_append]
  refine ⟨candidate35_safe M bounds wide t.s34,?_⟩
  intro z35 hz35
  have same35 : z35=t.s35 := Option.some.inj (hz35.symm.trans t.h35)
  subst z35
  rw [Safety.traceSafeList_append]
  refine ⟨candidate36_safe M bounds wide t.s35,?_⟩
  intro z36 hz36
  have same36 : z36=t.s36 := Option.some.inj (hz36.symm.trans t.h36)
  subst z36
  rw [Safety.traceSafeList_append]
  refine ⟨candidate37_safe M bounds wide t.s36,?_⟩
  intro z37 hz37
  have same37 : z37=t.s37 := Option.some.inj (hz37.symm.trans t.h37)
  subst z37
  rw [Safety.traceSafeList_append]
  refine ⟨candidate38_safe M bounds wide t.s37,?_⟩
  intro z38 hz38
  have same38 : z38=t.s38 := Option.some.inj (hz38.symm.trans t.h38)
  subst z38
  rw [Safety.traceSafeList_append]
  refine ⟨candidate39_safe M bounds wide t.s38,?_⟩
  intro z39 hz39
  have same39 : z39=t.s39 := Option.some.inj (hz39.symm.trans t.h39)
  subst z39
  rw [Safety.traceSafeList_append]
  refine ⟨candidate40_safe M bounds wide t.s39,?_⟩
  intro z40 hz40
  have same40 : z40=t.s40 := Option.some.inj (hz40.symm.trans t.h40)
  subst z40
  rw [Safety.traceSafeList_append]
  refine ⟨candidate41_safe M bounds wide t.s40,?_⟩
  intro z41 hz41
  have same41 : z41=t.s41 := Option.some.inj (hz41.symm.trans t.h41)
  subst z41
  rw [Safety.traceSafeList_append]
  refine ⟨candidate42_safe M bounds wide t.s41,?_⟩
  intro z42 hz42
  have same42 : z42=t.s42 := Option.some.inj (hz42.symm.trans t.h42)
  subst z42
  rw [Safety.traceSafeList_append]
  refine ⟨candidate43_safe M bounds wide t.s42,?_⟩
  intro z43 hz43
  have same43 : z43=t.s43 := Option.some.inj (hz43.symm.trans t.h43)
  subst z43
  rw [Safety.traceSafeList_append]
  refine ⟨candidate44_safe M bounds wide t.s43,?_⟩
  intro z44 hz44
  have same44 : z44=t.s44 := Option.some.inj (hz44.symm.trans t.h44)
  subst z44
  rw [Safety.traceSafeList_append]
  refine ⟨candidate45_safe M bounds wide t.s44,?_⟩
  intro z45 hz45
  have same45 : z45=t.s45 := Option.some.inj (hz45.symm.trans t.h45)
  subst z45
  rw [Safety.traceSafeList_append]
  refine ⟨candidate46_safe M bounds wide t.s45,?_⟩
  intro z46 hz46
  have same46 : z46=t.s46 := Option.some.inj (hz46.symm.trans t.h46)
  subst z46
  rw [Safety.traceSafeList_append]
  refine ⟨candidate47_safe M bounds wide t.s46,?_⟩
  intro z47 hz47
  have same47 : z47=t.s47 := Option.some.inj (hz47.symm.trans t.h47)
  subst z47
  rw [Safety.traceSafeList_append]
  refine ⟨candidate48_safe M bounds wide t.s47,?_⟩
  intro z48 hz48
  have same48 : z48=t.s48 := Option.some.inj (hz48.symm.trans t.h48)
  subst z48
  rw [Safety.traceSafeList_append]
  refine ⟨candidate49_safe M bounds wide t.s48,?_⟩
  intro z49 hz49
  have same49 : z49=t.s49 := Option.some.inj (hz49.symm.trans t.h49)
  subst z49
  rw [Safety.traceSafeList_append]
  refine ⟨candidate50_safe M bounds wide t.s49,?_⟩
  intro z50 hz50
  have same50 : z50=t.s50 := Option.some.inj (hz50.symm.trans t.h50)
  subst z50
  rw [Safety.traceSafeList_append]
  refine ⟨candidate51_safe M bounds wide t.s50,?_⟩
  intro z51 hz51
  have same51 : z51=t.s51 := Option.some.inj (hz51.symm.trans t.h51)
  subst z51
  rw [Safety.traceSafeList_append]
  refine ⟨candidate52_safe M bounds wide t.s51,?_⟩
  intro z52 hz52
  have same52 : z52=t.s52 := Option.some.inj (hz52.symm.trans t.h52)
  subst z52
  rw [Safety.traceSafeList_append]
  refine ⟨candidate53_safe M bounds wide t.s52,?_⟩
  intro z53 hz53
  have same53 : z53=t.s53 := Option.some.inj (hz53.symm.trans t.h53)
  subst z53
  rw [Safety.traceSafeList_append]
  refine ⟨candidate54_safe M bounds wide t.s53,?_⟩
  intro z54 hz54
  have same54 : z54=t.s54 := Option.some.inj (hz54.symm.trans t.h54)
  subst z54
  rw [Safety.traceSafeList_append]
  refine ⟨candidate55_safe M bounds wide t.s54,?_⟩
  intro z55 hz55
  have same55 : z55=t.s55 := Option.some.inj (hz55.symm.trans t.h55)
  subst z55
  rw [Safety.traceSafeList_append]
  refine ⟨candidate56_safe M bounds wide t.s55,?_⟩
  intro z56 hz56
  have same56 : z56=t.s56 := Option.some.inj (hz56.symm.trans t.h56)
  subst z56
  rw [Safety.traceSafeList_append]
  refine ⟨candidate57_safe M bounds wide t.s56,?_⟩
  intro z57 hz57
  have same57 : z57=t.s57 := Option.some.inj (hz57.symm.trans t.h57)
  subst z57
  rw [Safety.traceSafeList_append]
  refine ⟨candidate58_safe M bounds wide t.s57,?_⟩
  intro z58 hz58
  have same58 : z58=t.s58 := Option.some.inj (hz58.symm.trans t.h58)
  subst z58
  rw [Safety.traceSafeList_append]
  refine ⟨candidate59_safe M bounds wide t.s58,?_⟩
  intro z59 hz59
  have same59 : z59=t.s59 := Option.some.inj (hz59.symm.trans t.h59)
  subst z59
  rw [Safety.traceSafeList_append]
  refine ⟨candidate60_safe M bounds wide t.s59,?_⟩
  intro z60 hz60
  have same60 : z60=t.s60 := Option.some.inj (hz60.symm.trans t.h60)
  subst z60
  rw [Safety.traceSafeList_append]
  refine ⟨candidate61_safe M bounds wide t.s60,?_⟩
  intro z61 hz61
  have same61 : z61=t.s61 := Option.some.inj (hz61.symm.trans t.h61)
  subst z61
  rw [Safety.traceSafeList_append]
  refine ⟨candidate62_safe M bounds wide t.s61,?_⟩
  intro z62 hz62
  have same62 : z62=t.s62 := Option.some.inj (hz62.symm.trans t.h62)
  subst z62
  rw [Safety.traceSafeList_append]
  refine ⟨candidate63_safe M bounds wide t.s62,?_⟩
  intro z63 hz63
  have same63 : z63=t.s63 := Option.some.inj (hz63.symm.trans t.h63)
  subst z63
  rw [Safety.traceSafeList_append]
  refine ⟨candidate64_safe M bounds wide t.s63,?_⟩
  intro z64 hz64
  have same64 : z64=t.s64 := Option.some.inj (hz64.symm.trans t.h64)
  subst z64
  rw [Safety.traceSafeList_append]
  refine ⟨candidate65_safe M bounds wide t.s64,?_⟩
  intro z65 hz65
  have same65 : z65=t.s65 := Option.some.inj (hz65.symm.trans t.h65)
  subst z65
  rw [Safety.traceSafeList_append]
  refine ⟨candidate66_safe M bounds wide t.s65,?_⟩
  intro z66 hz66
  have same66 : z66=t.s66 := Option.some.inj (hz66.symm.trans t.h66)
  subst z66
  exact candidate67_safe M bounds wide t.s66
#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph

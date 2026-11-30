import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceTailDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.SecondHead
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.RotaryAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.JoinHead
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.KeyGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.QueryGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.Writeback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic)
open VeriTile.Triton.FP.FA4Shape.AbsorbDX
open ReferenceTailDonor
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceFinishSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16500000

private theorem capacities : Caps former := by
  constructor <;> decide +kernel

private theorem sourceSecondHead :
    stage91.surfaceBody = slice donorBody 469 4 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem secondHead (rest : Algebra Word) (start : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 456 4) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s91,t91⟩ := phase91 base s b c.vmul_26 c.vcat_8 c.vbmm_7
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 469 4) s s91 :=
    pin (t91) sourceSecondHead
  have checked : Trace (backend rest) former (slice donorBody 469 4) s s91 :=
    ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s91, ReferenceFinishSource.SecondHead.transport (backend rest) start s91 checked⟩

#axiomsClean secondHead

private theorem sourceRotaryAdjoints :
    stage92.surfaceBody ++ stage93.surfaceBody ++ stage94.surfaceBody ++ stage95.surfaceBody ++ stage96.surfaceBody ++ stage97.surfaceBody ++ stage98.surfaceBody ++ stage99.surfaceBody ++ stage100.surfaceBody ++ stage101.surfaceBody ++ stage102.surfaceBody ++ stage103.surfaceBody ++ stage104.surfaceBody ++ stage105.surfaceBody ++ stage106.surfaceBody ++ stage107.surfaceBody ++ stage108.surfaceBody ++ stage109.surfaceBody ++ stage110.surfaceBody ++ stage111.surfaceBody ++ stage112.surfaceBody = slice donorBody 473 106 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem rotaryAdjoints (rest : Algebra Word) (start : State Word)
    (sums : ReferenceTailDense.HasBf16Sums (arithmetic (primitive rest))) :
    ∃ t, Trace (backend rest) limits (slice targetBody 460 106) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s92,t92⟩ := execute92 base sums b c s
  obtain ⟨s93,t93⟩ := execute93 base b c s92
  obtain ⟨s94,t94⟩ := execute94 base b c s93
  obtain ⟨s95,t95⟩ := execute95 base b c s94
  obtain ⟨s96,t96⟩ := execute96 base b c s95
  obtain ⟨s97,t97⟩ := execute97 base b c s96
  obtain ⟨s98,t98⟩ := execute98 base b c s97
  obtain ⟨s99,t99⟩ := execute99 base b c s98
  obtain ⟨s100,t100⟩ := execute100 base b c s99
  obtain ⟨s101,t101⟩ := execute101 base b c s100
  obtain ⟨s102,t102⟩ := execute102 base b c s101
  obtain ⟨s103,t103⟩ := execute103 base b c s102
  obtain ⟨s104,t104⟩ := execute104 base b c s103
  obtain ⟨s105,t105⟩ := execute105 base b c s104
  obtain ⟨s106,t106⟩ := execute106 base b c s105
  obtain ⟨s107,t107⟩ := execute107 base b c s106
  obtain ⟨s108,t108⟩ := execute108 base b c s107
  obtain ⟨s109,t109⟩ := execute109 base b c s108
  obtain ⟨s110,t110⟩ := execute110 base b c s109
  obtain ⟨s111,t111⟩ := execute111 base b c s110
  obtain ⟨s112,t112⟩ := execute112 base b c s111
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 473 106) s s112 :=
    pin (t92.concat (t93.concat (t94.concat (t95.concat (t96.concat (t97.concat (t98.concat (t99.concat (t100.concat (t101.concat (t102.concat (t103.concat (t104.concat (t105.concat (t106.concat (t107.concat (t108.concat (t109.concat (t110.concat (t111.concat (t112))))))))))))))))))))) sourceRotaryAdjoints
  have checked : Trace (backend rest) former (slice donorBody 473 106) s s112 :=
    ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s112, ReferenceFinishSource.RotaryAdjoints.transport (backend rest) start s112 checked⟩

#axiomsClean rotaryAdjoints

private theorem sourceJoinHead :
    stage113.surfaceBody ++ stage114.surfaceBody ++ stage115.surfaceBody = slice donorBody 579 18 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem joinHead (rest : Algebra Word) (start : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 566 18) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s113,t113⟩ := execute113 base b c s
  obtain ⟨s114,t114⟩ := execute114 base b c s113
  obtain ⟨s115,t115⟩ := phase115 base s114 b c.vcat_9 c.vto_copy_5 c.vmm_6
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 579 18) s s115 :=
    pin (t113.concat (t114.concat (t115))) sourceJoinHead
  have checked : Trace (backend rest) former (slice donorBody 579 18) s s115 :=
    ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s115, ReferenceFinishSource.JoinHead.transport (backend rest) start s115 checked⟩

#axiomsClean joinHead

private theorem sourceKeyGradient :
    stage116.surfaceBody ++ stage117.surfaceBody ++ stage118.surfaceBody ++ stage119.surfaceBody ++ stage120.surfaceBody ++ stage121.surfaceBody ++ stage122.surfaceBody ++ stage123.surfaceBody ++ stage124.surfaceBody ++ stage125.surfaceBody ++ stage126.surfaceBody ++ stage127.surfaceBody ++ stage128.surfaceBody ++ stage129.surfaceBody ++ stage130.surfaceBody ++ stage131.surfaceBody = slice donorBody 597 84 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem keyGradient (rest : Algebra Word) (start : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 584 84) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s116,t116⟩ := execute116 base b c s
  obtain ⟨s117,t117⟩ := execute117 base b c s116
  obtain ⟨s118,t118⟩ := execute118 base b c s117
  obtain ⟨s119,t119⟩ := execute119 base b c s118
  obtain ⟨s120,t120⟩ := execute120 base b c s119
  obtain ⟨s121,t121⟩ := execute121 base b c s120
  obtain ⟨s122,t122⟩ := execute122 base b c s121
  obtain ⟨s123,t123⟩ := execute123 base b c s122
  obtain ⟨s124,t124⟩ := execute124 base b c s123
  obtain ⟨s125,t125⟩ := execute125 base b c s124
  obtain ⟨s126,t126⟩ := execute126 base b c s125
  obtain ⟨s127,t127⟩ := execute127 base b c s126
  obtain ⟨s128,t128⟩ := execute128 base b c s127
  obtain ⟨s129,t129⟩ := execute129 base b c s128
  obtain ⟨s130,t130⟩ := execute130 base b c s129
  obtain ⟨s131,t131⟩ := phase131 base s130 b c.vcat_11 c.vto_copy_3 c.vmm_7
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 597 84) s s131 :=
    pin (t116.concat (t117.concat (t118.concat (t119.concat (t120.concat (t121.concat (t122.concat (t123.concat (t124.concat (t125.concat (t126.concat (t127.concat (t128.concat (t129.concat (t130.concat (t131)))))))))))))))) sourceKeyGradient
  have checked : Trace (backend rest) former (slice donorBody 597 84) s s131 :=
    ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s131, ReferenceFinishSource.KeyGradient.transport (backend rest) start s131 checked⟩

#axiomsClean keyGradient

private theorem sourceQueryGradient :
    stage132.surfaceBody ++ stage133.surfaceBody ++ stage134.surfaceBody ++ stage135.surfaceBody ++ stage136.surfaceBody ++ stage137.surfaceBody ++ stage138.surfaceBody ++ stage139.surfaceBody ++ stage140.surfaceBody ++ stage141.surfaceBody ++ stage142.surfaceBody ++ stage143.surfaceBody ++ stage144.surfaceBody ++ stage145.surfaceBody ++ stage146.surfaceBody ++ stage147.surfaceBody = slice donorBody 681 87 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem queryGradient (rest : Algebra Word) (start : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 668 87) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s132,t132⟩ := phase132 base s b c.vcat_10 c.vto_copy_2 c.vmm_8
  obtain ⟨s133,t133⟩ := execute133 base b c s132
  obtain ⟨s134,t134⟩ := execute134 base b c s133
  obtain ⟨s135,t135⟩ := execute135 base b c s134
  obtain ⟨s136,t136⟩ := execute136 base b c s135
  obtain ⟨s137,t137⟩ := execute137 base b c s136
  obtain ⟨s138,t138⟩ := execute138 base b c s137
  obtain ⟨s139,t139⟩ := execute139 base b c s138
  obtain ⟨s140,t140⟩ := execute140 base b c s139
  obtain ⟨s141,t141⟩ := execute141 base b c s140
  obtain ⟨s142,t142⟩ := execute142 base b c s141
  obtain ⟨s143,t143⟩ := execute143 base b c s142
  obtain ⟨s144,t144⟩ := execute144 base b c s143
  obtain ⟨s145,t145⟩ := execute145 base b c s144
  obtain ⟨s146,t146⟩ := execute146 base b c s145
  obtain ⟨s147,t147⟩ := phase147 base s146 b c.vto_copy_31 c.vto_copy c.vmm_9
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 681 87) s s147 :=
    pin (t132.concat (t133.concat (t134.concat (t135.concat (t136.concat (t137.concat (t138.concat (t139.concat (t140.concat (t141.concat (t142.concat (t143.concat (t144.concat (t145.concat (t146.concat (t147)))))))))))))))) sourceQueryGradient
  have checked : Trace (backend rest) former (slice donorBody 681 87) s s147 :=
    ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s147, ReferenceFinishSource.QueryGradient.transport (backend rest) start s147 checked⟩

#axiomsClean queryGradient

private theorem sourceWriteback :
    stage148.surfaceBody ++ stage149.surfaceBody = slice donorBody 768 9 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem writeback (rest : Algebra Word) (start : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 755 9) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s148,t148⟩ := execute148 base b c s
  obtain ⟨s149,t149⟩ := execute149 base b c s148
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 768 9) s s149 :=
    pin (t148.concat (t149)) sourceWriteback
  have checked : Trace (backend rest) former (slice donorBody 768 9) s s149 :=
    ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s149, ReferenceFinishSource.Writeback.transport (backend rest) start s149 checked⟩

#axiomsClean writeback

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety

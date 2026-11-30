import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.QueryRmsSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.QueryRmsSource.Write
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceTailDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.QueryRmsSource.Names






namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceQueryFinish

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic)
open VeriTile.Triton.FP.FA4Shape.AbsorbDX
open local_mla_fa4_absorb_varlen_dx.ReferenceTailDonor
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open QueryRmsSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16500000

private theorem capacities : Caps former := by
  constructor <;> decide +kernel

private theorem sourceQueryGradient :
    stage133.surfaceBody ++ stage134.surfaceBody ++ stage135.surfaceBody ++ stage136.surfaceBody ++ stage137.surfaceBody ++ stage138.surfaceBody ++ stage139.surfaceBody ++ stage140.surfaceBody ++ stage141.surfaceBody ++ stage142.surfaceBody ++ stage143.surfaceBody ++ stage144.surfaceBody ++ stage145.surfaceBody ++ stage146.surfaceBody ++ stage147.surfaceBody = slice donorBody 689 79 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem queryGradient (rest : Algebra Word) (start : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 676 79) start t := by
  let base := arithmetic (primitive rest)
  let s := relabel names.symm start
  let b := former
  have c : Caps b := capacities
  obtain ⟨s133,t133⟩ := execute133 base b c s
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
  have ell : Trace (VeriTile.Triton.FP.FA4Shape.AbsorbDX.model base) b (slice donorBody 689 79) s s147 :=
    pin (t133.concat (t134.concat (t135.concat (t136.concat (t137.concat (t138.concat (t139.concat (t140.concat (t141.concat (t142.concat (t143.concat (t144.concat (t145.concat (t146.concat (t147))))))))))))))) sourceQueryGradient
  have checked : Trace (backend rest) former (slice donorBody 689 79) s s147 :=
    local_mla_fa4_absorb_varlen_dx.ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s147, QueryRmsSource.Normalize.transport (backend rest) start s147 checked⟩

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
    local_mla_fa4_absorb_varlen_dx.ReferenceAlgebra.model_compatible rest ▸ ell
  exact ⟨relabel names s149, QueryRmsSource.Write.transport (backend rest) start s149 checked⟩

#axiomsClean writeback

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceQueryFinish

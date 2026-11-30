import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRmsSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.Proofs.FP.Dense20
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.Proofs.FP.Dense21
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.Proofs.FP.Dense22
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.Proofs.FP.Dense23

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceRms

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape.NonabsorbDX
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceRmsSource (slice donor target names former limits)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 18000000

private theorem source : stage116.surfaceBody ++ (stage117.surfaceBody ++ (stage118.surfaceBody ++ (stage119.surfaceBody ++ (stage120.surfaceBody ++ (stage121.surfaceBody ++ (stage122.surfaceBody ++ (stage123.surfaceBody ++ (stage124.surfaceBody ++ (stage125.surfaceBody ++ (stage126.surfaceBody ++ (stage127.surfaceBody ++ (stage128.surfaceBody ++ (stage129.surfaceBody ++ (stage130.surfaceBody)))))))))))))) = slice donor 597 76 := rfl

private theorem model_compatible (rest : Algebra Word) :
    model (arithmetic (primitive rest)) = backend rest :=
  local_mla_fa4_absorb_varlen_dx.ReferenceAlgebra.model_compatible rest

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice target 584 76) s t := by
  let cfg := arithmetic (primitive rest)
  let initial := relabel names.symm s
  obtain ⟨s117, t116⟩ := trace116 cfg 32768 initial former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s118, t117⟩ := trace117 cfg 32768 s117 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s119, t118⟩ := trace118 cfg 32768 s118 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s120, t119⟩ := trace119 cfg 32768 s119 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s121, t120⟩ := trace120 cfg 128 s120 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s122, t121⟩ := trace121 cfg 128 s121 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s123, t122⟩ := trace122 cfg 128 s122 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s124, t123⟩ := trace123 cfg 128 s123 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s125, t124⟩ := trace124 cfg 32768 s124 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s126, t125⟩ := trace125 cfg 32768 s125 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s127, t126⟩ := trace126 cfg 32768 s126 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s128, t127⟩ := trace127 cfg 32768 s127 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s129, t128⟩ := trace128 cfg 32768 s128 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s130, t129⟩ := trace129 cfg 32768 s129 former (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s131, t130⟩ := trace130 cfg 40960 s130 former (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [width116_exact, width117_exact, width118_exact, width119_exact, width120_exact, width121_exact, width122_exact, width123_exact, width124_exact, width125_exact, width126_exact, width127_exact, width128_exact, width129_exact, width130_exact] at t116 t117 t118 t119 t120 t121 t122 t123 t124 t125 t126 t127 t128 t129 t130
  have complete : Trace (model cfg) former (slice donor 597 76) initial s131 :=
    pin (t116.concat (t117.concat (t118.concat (t119.concat (t120.concat (t121.concat (t122.concat (t123.concat (t124.concat (t125.concat (t126.concat (t127.concat (t128.concat (t129.concat t130)))))))))))))) source
  exact ⟨relabel names s131, ReferenceRmsSource.execute (backend rest) s s131
    (model_compatible rest ▸ complete)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceRms

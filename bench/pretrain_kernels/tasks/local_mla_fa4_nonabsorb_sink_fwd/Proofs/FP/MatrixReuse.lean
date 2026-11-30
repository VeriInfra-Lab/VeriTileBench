import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original61OutputStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MatrixReuse
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
  (widthOriginal61 runOutputOriginal61At MemoryAs bf nan16 model)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option pp.maxSteps 220

private def names : Renaming :=
  Renaming.registerOnly
    (((Equiv.swap "r61_row" "r64_row").trans (Equiv.swap "r61_col" "r64_col")).trans
  (((Equiv.swap "r61_lane" "r64_lane").trans (Equiv.swap "r61_left" "r64_left")).trans
  ((Equiv.swap "r61_right" "r64_right").trans (Equiv.swap "r61_value" "r64_value"))))


theorem corresponding_projection :
    ProgramCorrespondence names (widthOriginal61 131072 16384 256 512).surfaceBody
      ((Kernels.original.surfaceBody.drop 337).take 8) := by
  prove_register_correspondence

#axiomsClean corresponding_projection

theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (left : MemoryAs s "vbmm_1" 262144 (fun _ => bf nan16))
    (right : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16))
    (readLeft : 262144 ≤ limits "vbmm_1") (readRight : 524288 ≤ limits "vto_copy_6")
    (writeCapacity : 131072 ≤ limits "vmm_4") :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 337).take 8) s t ∧
      t.mem "vmm_4" 0 = bf nan16 := by
  let seed := relabel names.symm s
  obtain ⟨u, evaluated, _, word⟩ := runOutputOriginal61At rest limits 131072 16384 seed
    left right readLeft readRight writeCapacity rfl rfl
  have completed := corresponding_projection.transfer (model rest) limits s u
    evaluated.ran evaluated.safe
  exact ⟨relabel names u, ⟨completed.1, completed.2⟩, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MatrixReuse

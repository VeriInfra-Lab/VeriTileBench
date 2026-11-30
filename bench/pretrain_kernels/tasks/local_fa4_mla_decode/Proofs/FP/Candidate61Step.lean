import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate61At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 16384 ≤ b "candidate_vcat") (fit : rows ≤ 16384) (capacity : rows ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthCandidate61 rows).surfaceBody "out" rows s t := by
  let next := runCandidate61 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate61 rest rows s b r0 fit capacity⟩,
    frameCandidate61 rest rows s⟩

theorem stepCandidate61 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate61.surfaceBody "out" 16384 s t := by
  rw [←widthCandidate61_exact]
  exact stepCandidate61At rest b 16384 s (fit "candidate_vcat" 16384 (by decide)) (Nat.le_refl _) (fit "out" 16384 (by decide))

#axiomsClean stepCandidate61At
#axiomsClean stepCandidate61
end
end VeriTile.Triton.FP.FA4MLA.Decode

import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate57
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate57At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vmasked_fill_3") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vsoftmax_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate57 rows).surfaceBody "candidate_vsoftmax_3" rows s t := by
  let next := runCandidate57 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate57 rest rows s b r0 fit capacity⟩,
    frameCandidate57 rest rows s⟩

theorem stepCandidate57 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate57.surfaceBody "candidate_vsoftmax_3" 2048 s t := by
  rw [←widthCandidate57_exact]
  exact stepCandidate57At rest b 2048 s (fit "candidate_vmasked_fill_3" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vsoftmax_3" 2048 (by decide))

#axiomsClean stepCandidate57At
#axiomsClean stepCandidate57
end
end VeriTile.Triton.FP.FA4MLA.Decode

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate145
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate145At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vneg_20") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vneg_21") :
    ∃ t, WriteStep (model rest) b (widthCandidate145 rows).surfaceBody "candidate_vneg_21" rows s t := by
  let next := runCandidate145 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate145 rest rows s b r0 fit capacity⟩,
    frameCandidate145 rest rows s⟩

theorem stepCandidate145 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate145.surfaceBody "candidate_vneg_21" 32 s t := by
  rw [←widthCandidate145_exact]
  exact stepCandidate145At rest b 32 s (fit "candidate_vneg_20" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_21" 32 (by decide))

#axiomsClean stepCandidate145At
#axiomsClean stepCandidate145
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

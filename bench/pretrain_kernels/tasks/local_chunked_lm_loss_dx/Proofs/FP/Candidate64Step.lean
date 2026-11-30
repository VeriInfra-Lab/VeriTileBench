import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate64
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate64At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_11") (r1 : 96 ≤ b "candidate_vsum_13") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vdiv_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate64 rows).surfaceBody "candidate_vdiv_1" rows s t := by
  let next := runCandidate64 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate64 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate64 rest rows s⟩

theorem stepCandidate64 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate64.surfaceBody "candidate_vdiv_1" 96 s t := by
  rw [←widthCandidate64_exact]
  exact stepCandidate64At rest b 96 s (fit "candidate_vneg_11" 96 (by decide)) (fit "candidate_vsum_13" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vdiv_1" 96 (by decide))

#axiomsClean stepCandidate64At
#axiomsClean stepCandidate64
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate152
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate152At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vadd_24") (r1 : 320 ≤ b "parameter1") (r2 : 32 ≤ b "candidate_vadd_23") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vscatter_6") :
    ∃ t, WriteStep (model rest) b (widthCandidate152 rows).surfaceBody "candidate_vscatter_6" rows s t := by
  let next := runCandidate152 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate152 rest rows s b r0 r1 r2 fit capacity⟩,
    frameCandidate152 rest rows s⟩

theorem stepCandidate152 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate152.surfaceBody "candidate_vscatter_6" 32768 s t := by
  rw [←widthCandidate152_exact]
  exact stepCandidate152At rest b 32768 s (fit "candidate_vadd_24" 32768 (by decide)) (fit "parameter1" 320 (by decide)) (fit "candidate_vadd_23" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_6" 32768 (by decide))

#axiomsClean stepCandidate152At
#axiomsClean stepCandidate152
end
end VeriTile.Triton.FP.ChunkedLM.DX

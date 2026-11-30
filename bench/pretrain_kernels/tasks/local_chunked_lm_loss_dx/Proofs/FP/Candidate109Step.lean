import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate109
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate109At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_15") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vscatter_add_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate109 rows).surfaceBody "candidate_vscatter_add_2" rows s t := by
  let next := runCandidate109 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate109 rest rows s b r0 fit capacity⟩,
    frameCandidate109 rest rows s⟩

theorem stepCandidate109 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate109.surfaceBody "candidate_vscatter_add_2" 96 s t := by
  rw [←widthCandidate109_exact]
  exact stepCandidate109At rest b 96 s (fit "candidate_vneg_15" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_add_2" 96 (by decide))

#axiomsClean stepCandidate109At
#axiomsClean stepCandidate109
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate167
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate167At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "candidate_vadd_21") (r1 : 65536 ≤ b "candidate_vmm_15") (fit : rows ≤ 65536) (capacity : rows ≤ b "candidate_vadd_27") :
    ∃ t, WriteStep (model rest) b (widthCandidate167 rows).surfaceBody "candidate_vadd_27" rows s t := by
  let next := runCandidate167 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate167 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate167 rest rows s⟩

theorem stepCandidate167 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate167.surfaceBody "candidate_vadd_27" 65536 s t := by
  rw [←widthCandidate167_exact]
  exact stepCandidate167At rest b 65536 s (fit "candidate_vadd_21" 65536 (by decide)) (fit "candidate_vmm_15" 65536 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_27" 65536 (by decide))

#axiomsClean stepCandidate167At
#axiomsClean stepCandidate167
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

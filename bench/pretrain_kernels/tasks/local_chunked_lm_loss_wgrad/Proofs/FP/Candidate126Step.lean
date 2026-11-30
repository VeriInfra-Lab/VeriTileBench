import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate126
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate126At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "candidate_vadd_15") (r1 : 65536 ≤ b "candidate_vmm_12") (fit : rows ≤ 65536) (capacity : rows ≤ b "candidate_vadd_21") :
    ∃ t, WriteStep (model rest) b (widthCandidate126 rows).surfaceBody "candidate_vadd_21" rows s t := by
  let next := runCandidate126 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate126 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate126 rest rows s⟩

theorem stepCandidate126 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate126.surfaceBody "candidate_vadd_21" 65536 s t := by
  rw [←widthCandidate126_exact]
  exact stepCandidate126At rest b 65536 s (fit "candidate_vadd_15" 65536 (by decide)) (fit "candidate_vmm_12" 65536 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_21" 65536 (by decide))

#axiomsClean stepCandidate126At
#axiomsClean stepCandidate126
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

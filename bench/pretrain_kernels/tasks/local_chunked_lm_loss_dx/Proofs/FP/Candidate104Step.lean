import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate104
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate104At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vdiv_2") (r1 : 98304 ≤ b "candidate_vexp_9") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vmul_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate104 rows).surfaceBody "candidate_vmul_19" rows s t := by
  let next := runCandidate104 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate104 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate104 rest rows s⟩

theorem stepCandidate104 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate104.surfaceBody "candidate_vmul_19" 98304 s t := by
  rw [←widthCandidate104_exact]
  exact stepCandidate104At rest b 98304 s (fit "candidate_vdiv_2" 96 (by decide)) (fit "candidate_vexp_9" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_19" 98304 (by decide))

#axiomsClean stepCandidate104At
#axiomsClean stepCandidate104
end
end VeriTile.Triton.FP.ChunkedLM.DX

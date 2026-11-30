import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate149
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate149At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vdiv_3") (r1 : 32768 ≤ b "candidate_vexp_11") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vmul_24") :
    ∃ t, WriteStep (model rest) b (widthCandidate149 rows).surfaceBody "candidate_vmul_24" rows s t := by
  let next := runCandidate149 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate149 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate149 rest rows s⟩

theorem stepCandidate149 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate149.surfaceBody "candidate_vmul_24" 32768 s t := by
  rw [←widthCandidate149_exact]
  exact stepCandidate149At rest b 32768 s (fit "candidate_vdiv_3" 32 (by decide)) (fit "candidate_vexp_11" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_24" 32768 (by decide))

#axiomsClean stepCandidate149At
#axiomsClean stepCandidate149
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate94
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate94At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_14") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmul_15") :
    ∃ t, WriteStep (model rest) b (widthCandidate94 rows).surfaceBody "candidate_vmul_15" rows s t := by
  let next := runCandidate94 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate94 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate94 rest rows s⟩

theorem stepCandidate94 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate94.surfaceBody "candidate_vmul_15" 96 s t := by
  rw [←widthCandidate94_exact]
  exact stepCandidate94At rest b 96 s (fit "candidate_vneg_14" 96 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_15" 96 (by decide))

#axiomsClean stepCandidate94At
#axiomsClean stepCandidate94
end
end VeriTile.Triton.FP.ChunkedLM.DX

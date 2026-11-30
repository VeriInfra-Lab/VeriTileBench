import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate60
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate60At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 4096 ≤ b "candidate_vmm") (r1 : 4096 ≤ b "candidate_vmm_1") (r2 : 4096 ≤ b "candidate_vmm_2") (r3 : 4096 ≤ b "candidate_vmm_3") (fit : rows ≤ 16384) (capacity : rows ≤ b "candidate_vcat") :
    ∃ t, WriteStep (model rest) b (widthCandidate60 rows).surfaceBody "candidate_vcat" rows s t := by
  let next := runCandidate60 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate60 rest rows s b r0 r1 r2 r3 fit capacity⟩,
    frameCandidate60 rest rows s⟩

theorem stepCandidate60 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate60.surfaceBody "candidate_vcat" 16384 s t := by
  rw [←widthCandidate60_exact]
  exact stepCandidate60At rest b 16384 s (fit "candidate_vmm" 4096 (by decide)) (fit "candidate_vmm_1" 4096 (by decide)) (fit "candidate_vmm_2" 4096 (by decide)) (fit "candidate_vmm_3" 4096 (by decide)) (Nat.le_refl _) (fit "candidate_vcat" 16384 (by decide))

#axiomsClean stepCandidate60At
#axiomsClean stepCandidate60
end
end VeriTile.Triton.FP.FA4MLA.Decode

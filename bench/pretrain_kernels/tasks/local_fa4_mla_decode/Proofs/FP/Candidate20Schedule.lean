import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate20Flow

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareCandidate20 in
theorem execute_candidate20_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b candidate20.surfaceBody s t ∧ MatrixFrame "candidate_vbmm_3" s t := by
  let start := prepareCandidate20 rest 256 512 s
  have init : Trace (model rest) b (startCandidate20 256 512) s start.val :=
    ⟨start.property,safePrepareCandidate20 rest 256 512 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareCandidate20; rfl
  have frame : MatrixFrame "candidate_vbmm_3" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<8) (axes : AxesCandidate20 256 512 u) :
      ∃ t, Trace (model rest) b (bodyCandidate20 256 512) (u.setReg "r20_group" .nat [] (fun _=>g)) t ∧ AxesCandidate20 256 512 t ∧
        MatrixFrame "candidate_vbmm_3" u t := by
    obtain ⟨t,ran⟩ := candidate_dot_step20 rest b 256 512 u g axes (by decide) inside
      (fit "candidate_vto_copy_7" 4096 (by decide))
      (fit "candidate_vto_copy_8" 131072 (by decide))
      (fit "candidate_vbmm_3" 2048 (by decide))
    exact ⟨t,ran.trace,ran.axes,fun r x other=>ran.frame r x (Or.inl other)⟩
  obtain ⟨t,tail,kept⟩ := frame_after_grouped (model rest) b "r20_group" 8
    (bodyCandidate20 256 512) "candidate_vbmm_3" (AxesCandidate20 256 512) s start.val (preparedCandidate20 rest 256 512 s) frame each
  refine ⟨t,?_,kept⟩
  rw [←widthCandidate20_exact,splitCandidate20]
  exact init.concat tail

#axiomsClean execute_candidate20_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
